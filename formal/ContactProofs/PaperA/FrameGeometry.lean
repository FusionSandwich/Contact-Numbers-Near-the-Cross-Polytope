/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FrameEnd
import ContactProofs.PaperA.OutsideData
import ContactProofs.PaperA.Survivors
import ContactProofs.PaperA.GraphDegrees
import ContactProofs.PaperA.CriticalCenter

/-! # Critical spheres with few outside points in a configuration -/

open Classical Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {X Z T : Finset (E d)} {c : E d}

theorem ray_touch {x y : E d} (hx : 0 < excess c x) (hy : 0 < excess c y) (h : dist x y = 1) :
    ⟪ray c x,ray c y⟫ = (excess c x)⁻¹ + (excess c y)⁻¹ := by
  have he := norm_sub_sq_real (x - c) (y - c)
  rw [sub_sub_sub_cancel_right,← dist_eq_norm,h,← dist_eq_norm,← dist_eq_norm] at he
  have hi : ⟪x - c,y - c⟫ = (excess c x + excess c y) / 2 := by unfold excess; linarith
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [ray,ray,real_inner_smul_left,real_inner_smul_right,hi]
  have := hx.ne'
  have := hy.ne'
  field_simp
  linear_combination (excess c x + excess c y) * h2

theorem frame_exists (hc : OnSphere Z c) (hZ : Separated Z)
    (hs : Z.card = d + (criticalParts (N Z)).card) (hA : 0 < (criticalParts (N Z)).card)
    (hT : AllTouch T) (hTm : ∀ x ∈ T, misses Z x = (criticalParts (N Z)).card)
    (hoff : ∀ x ∈ T, dist x c ^ 2 ≠ 1/2) (hsep : ∀ x ∈ T, ∀ z ∈ Z, 1 ≤ dist x z) :
    ∃ y, Frame (radial (Z := Z) c) (fun x : T => ray c x.val) (fun x => (excess c x.val)⁻¹)
      (criticalParts (N Z)) y := by
  have hp : ∀ x ∈ T, 0 < excess c x := fun x hx =>
    sub_pos.mpr (hc.radius_gt hZ hA (hoff x hx) (hsep x hx))
  have hex : ∀ C : Finset Z, ∃ u : Z → ℝ, C ∈ criticalParts (N Z) →
      (∀ i ∈ C, 0 < u i) ∧ ∑ i ∈ C, u i = 1 ∧ ∑ i ∈ C, u i • radial c i = 0 := by
    intro C
    by_cases hC : C ∈ criticalParts (N Z)
    swap
    · exact ⟨0,fun h => absurd h hC⟩
    obtain ⟨u,hu,hpos,hk,_⟩ := critical_generator hZ hC
    obtain ⟨i,hi⟩ := component_nonempty (mem_filter.mp hC).1
    have hS : 0 < ∑ i ∈ C, u i := sum_pos hpos ⟨i,hi⟩
    refine ⟨fun i => (∑ i ∈ C, u i)⁻¹ * u i,fun _ => ⟨fun i hi =>
      mul_pos (inv_pos.mpr hS) (hpos i hi),by rw [← mul_sum,inv_mul_cancel₀ hS.ne'],?_⟩⟩
    have h0 := hc.balance hk
    rw [← sum_subset (subset_univ C) fun i _ hi => by rw [hu i hi,zero_smul]] at h0
    simp only [mul_smul,← smul_sum]
    have : ∑ i ∈ C, u i • radial c i = 0 := by
      simp only [radial,smul_comm _ (Real.sqrt 2)]
      rw [← smul_sum,h0,smul_zero]
    rw [this,smul_zero]
  choose u hu using hex
  have hcoord : ∀ x : T, ∀ i : Z, ⟪ray c x.val,radial c i⟫ ≠ 1 ↔ dist x.val i.val ≠ 1 :=
    fun x i => not_congr (ray_contact (hp _ x.property) (hc _ i.property)).2.symm
  have hpc : ∀ C ∈ criticalParts (N Z), ∀ i ∈ C, piece (N Z) i = C := fun C hC i hi =>
    piece_eq (mem_filter.mp hC).1 hi
  refine ⟨fun i => u (piece (N Z) i) i,?_⟩
  refine
    { unit := hc.radial_unit
      neg := fun i j hij => ?_
      disj := fun C hC D hD hne => crit_disjoint hC hD hne
      two := fun C hC => hc.two_le hC
      orth := fun C hC i hi j hj => hc.radial_orth hZ (mem_filter.mp hC).1 hi hj
      pos := fun C hC i hi => ?_
      sum := fun C hC => ?_
      zero := fun C hC => ?_
      one := fun x C hC => ?_
      rest := fun x i hi => ?_
      gpos := fun x => inv_pos.mpr (hp _ x.property)
      norm := fun x => ?_
      touch := fun x x' hne => ?_
      size := by rw [Fintype.card_coe]; exact hs
      det := fun w hw => hc.determine hZ hs (v := 0) fun i => by rw [hw i,inner_zero_left] }
  · rw [hc.radial_inner]
    have : 1 ≤ dist i.val j.val := hZ i.property j.property (Subtype.val_injective.ne hij)
    nlinarith
  · simp only [hpc C hC i hi]; exact (hu C hC).1 i hi
  · rw [← (hu C hC).2.1]
    exact sum_congr rfl fun i hi => by rw [hpc C hC i hi]
  · rw [← (hu C hC).2.2]
    exact sum_congr rfl fun i hi => by rw [hpc C hC i hi]
  · simp only [hcoord]
    exact (hc.exact_misses hZ (hoff _ x.property) (hTm _ x.property)).2 C hC
  · by_contra h
    exact hi _ ((hc.exact_misses hZ (hoff _ x.property) (hTm _ x.property)).1 i
      ((hcoord x i).mp h)) (self_mem_piece _ _)
  · have h := ray_length (hp _ x.property)
    rw [real_inner_self_eq_norm_sq]
    have := (hp _ x.property).ne'
    field_simp
    linarith
  · exact ray_touch (hp _ x.property) (hp _ x'.property)
      (hT _ x.property _ x'.property (Subtype.val_injective.ne hne))

/-- Counting the noncontacts on the sphere by components. -/
theorem around_total (hc : OnSphere Z c) (hZ : Separated Z) (A : Finset (Finset Z))
    (hA : ∀ C ∈ A, ∀ D ∈ A, C ≠ D → Disjoint C D) :
    ∑ C ∈ A, around (radial (Z := Z) c) C + ∑ i ∈ univ \ A.biUnion id,
      (univ.filter fun j => j ≠ i ∧ ⟪radial c i,radial c j⟫ ≠ 0).card ≤ 2 * noncontacts Z := by
  have hd : ∀ i : Z, (univ.filter fun j => j ≠ i ∧ ⟪radial c i,radial c j⟫ ≠ 0).card =
      (neighbors Z i.val).card := by
    intro i
    refine card_bij (fun j _ => j.val) (fun j hj => ?_) (fun _ _ _ _ h => Subtype.ext h)
      fun x hx => ?_
    · obtain ⟨_,hne,h⟩ := mem_filter.mp hj
      rw [hc.radial_inner] at h
      have h1 : 1 ≤ dist i.val j.val := hZ i.property j.property (Subtype.val_injective.ne hne.symm)
      refine neighbor_mem.mpr ⟨j.property,lt_of_le_of_ne h1 fun e => h (by rw [← e]; norm_num)⟩
    · obtain ⟨hx,h⟩ := neighbor_mem.mp hx
      refine ⟨⟨x,hx⟩,mem_filter.mpr ⟨mem_univ _,fun e => ?_,?_⟩,rfl⟩
      · rw [← e,dist_self] at h; norm_num at h
      · rw [hc.radial_inner]
        have : (1:ℝ) < dist i.val x ^ 2 := by nlinarith
        exact (by linarith : 1 - dist i.val x ^ 2 < 0).ne
  rw [← degree_handshake hZ,← sum_coe_sort Z,← sum_congr rfl fun i _ => hd i,
    ← sum_sdiff (subset_univ (A.biUnion id)),add_comm,sum_biUnion (t := id)
      (fun C hC D hD hne => hA C hC D hD hne)]
  refine Nat.add_le_add_left (sum_le_sum fun C _ => sum_le_sum fun i _ => ?_) _
  refine card_le_card fun j hj => ?_
  simp only [mem_filter,mem_univ,true_and] at hj ⊢
  exact hj.2

theorem around_tree (hc : OnSphere Z c) (hZ : Separated Z) {C : Finset Z}
    (hC : C ∈ criticalParts (N Z)) : 2 * (C.card - 1) ≤ around (radial (Z := Z) c) C := by
  have hsub : partPoints C ⊆ Z := partPoints_subset C
  have h1 := (component_linked (mem_filter.mp hC).1).tree_bound
  rw [card_partPoints] at h1
  have h2 := degree_handshake (separated_subset hZ hsub)
  have h3 : ∑ x ∈ partPoints C, (neighbors (partPoints C) x).card ≤ around (radial (Z := Z) c) C := by
    unfold partPoints around
    rw [sum_image fun _ _ _ _ h => Subtype.ext h]
    refine sum_le_sum fun i hi => ?_
    refine card_le_card_of_surjOn (fun j => j.val) fun x hx => ?_
    obtain ⟨hx,h⟩ := neighbor_mem.mp (mem_coe.mp hx)
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    refine ⟨j,?_,rfl⟩
    simp only [coe_filter,Set.mem_setOf_eq]
    refine ⟨hj,fun e => ?_,?_⟩
    · rw [e,dist_self] at h; norm_num at h
    · rw [hc.radial_inner]
      have : (1:ℝ) < dist i.val j.val ^ 2 := by nlinarith
      exact (by linarith : 1 - dist i.val j.val ^ 2 < 0).ne
  omega

/-- The outside points which are as cheap as possible. -/
theorem cheap (hX : Separated X) (c : E d) (hA : 0 < (criticalParts (N (sphereSlice X c))).card)
    (hs : (sphereSlice X c).card = d + (criticalParts (N (sphereSlice X c))).card) :
    let Z := sphereSlice X c
    let q := (criticalParts (N Z)).card
    ∃ T ⊆ X \ Z, X.card - Z.card + noncontacts Z + (X.card - Z.card) * q ≤
      T.card + noncontacts X ∧ ∃ y, Frame (radial (Z := Z) c) (fun x : T => ray c x.val)
        (fun x => (excess c x.val)⁻¹) (criticalParts (N Z)) y := by
  intro Z q
  have hz : Z ⊆ X := slice_subset X c
  have hc : OnSphere Z c := slice_sphere X c
  have hZ := separated_subset hX hz
  have hoff : ∀ x ∈ X, x ∉ Z → dist x c ^ 2 ≠ 1/2 := fun x hx hn he =>
    hn (mem_filter.mpr ⟨hx,he⟩)
  obtain ⟨T,hT,ht,hm,hcard⟩ := outside_survivors hz q fun x hx hn => hc.misses_le hZ (hoff x hx hn)
  refine ⟨T,hT,hcard,frame_exists hc hZ hs hA ht hm (fun x hx => ?_) fun x hx z hzz => ?_⟩
  · obtain ⟨h1,h2⟩ := mem_sdiff.mp (hT hx); exact hoff x h1 h2
  · obtain ⟨h1,h2⟩ := mem_sdiff.mp (hT hx)
    exact hX h1 (hz hzz) fun e => h2 (e ▸ hzz)

theorem rest_orth {A : Finset (Finset Z)}
    (h : ∑ i ∈ univ \ A.biUnion id,
      (univ.filter fun j => j ≠ i ∧ ⟪radial c i,radial c j⟫ ≠ 0).card = 0) :
    ∀ i j : Z, i ≠ j → (∀ C ∈ A, i ∉ C) → (∀ C ∈ A, j ∉ C) → ⟪radial c i,radial c j⟫ = 0 := by
  intro i j hij hi _
  have h1 := sum_eq_zero_iff.mp h i (mem_sdiff.mpr ⟨mem_univ _,fun hh => by
    obtain ⟨C,hC,hh⟩ := mem_biUnion.mp hh
    exact hi C hC hh⟩)
  by_contra hn
  have : j ∈ univ.filter fun j => j ≠ i ∧ ⟪radial c i,radial c j⟫ ≠ 0 :=
    mem_filter.mpr ⟨mem_univ _,hij.symm,hn⟩
  rw [card_eq_zero.mp h1] at this
  exact absurd this (notMem_empty j)

/-- No critical sphere has exactly `d-1` outside points. -/
theorem no_five (hd : 9 ≤ d) (hX : Separated X) (hn : X.card = 2*d+4)
    (he : noncontacts X ≤ 5*d+3) (hs : (sphereSlice X c).card = d+5)
    (hq : (criticalParts (N (sphereSlice X c))).card = 5) : False := by
  obtain ⟨T,hT,hcard,y,F⟩ := cheap hX c (by omega) (by omega)
  have hc : OnSphere (sphereSlice X c) c := slice_sphere X c
  have hz := slice_subset X c
  have hZ := separated_subset hX hz
  have h1 := around_total hc hZ _ F.disj
  have hTc := card_le_card hT
  rw [card_sdiff_of_subset hz] at hTc
  have hu := F.union_card
  have hu2 : ∑ C ∈ criticalParts (N (sphereSlice X c)), C.card =
      ∑ C ∈ criticalParts (N (sphereSlice X c)), (C.card - 1) + 5 := by
    rw [← hq,card_eq_sum_ones,← sum_add_distrib]
    exact sum_congr rfl fun C hC => by have := F.two C hC; omega
  have h2 : ∀ B ⊆ criticalParts (N (sphereSlice X c)),
      2 * ∑ C ∈ B, (C.card - 1) ≤ ∑ C ∈ B, around (radial (Z := sphereSlice X c) c) C := by
    intro B hB
    rw [mul_sum]
    exact sum_le_sum fun C hC => around_tree hc hZ (hB hC)
  have h2' := h2 _ (Subset.refl _)
  have hsplit : ∀ B ⊆ criticalParts (N (sphereSlice X c)),
      ∑ C ∈ B, around (radial (Z := sphereSlice X c) c) C +
        ∑ i ∈ univ \ (criticalParts (N (sphereSlice X c))).biUnion id,
        (univ.filter fun j => j ≠ i ∧ ⟪radial c i,radial c j⟫ ≠ 0).card ≤
      2 * ∑ C ∈ B, (C.card - 1) + 2 * (noncontacts (sphereSlice X c) -
        ∑ C ∈ criticalParts (N (sphereSlice X c)), (C.card - 1)) := by
    intro B hB
    have h3 := h2 (criticalParts (N (sphereSlice X c)) \ B) sdiff_subset
    have h4 := sum_sdiff (f := fun C => C.card - 1) hB
    have h5 := sum_sdiff (f := fun C => around (radial (Z := sphereSlice X c) c) C) hB
    omega
  rw [hs,hq,hn] at hcard
  rw [hn,hs] at hTc
  refine F.absurd_five (t := noncontacts (sphereSlice X c) -
    ∑ C ∈ criticalParts (N (sphereSlice X c)), (C.card - 1)) hd hq (by omega)
    (by rw [Fintype.card_coe]; omega) (fun C hC D hD hne => ?_) (fun h0 C hC => ?_) fun h0 => ?_
  · have := hsplit {C,D} (by
      intro B hB
      rcases mem_insert.mp hB with e | e
      · rwa [e]
      · rwa [mem_singleton.mp e])
    rw [sum_pair hne,sum_pair hne] at this
    omega
  · have := hsplit {C} (singleton_subset_iff.mpr hC)
    rw [sum_singleton,sum_singleton] at this
    omega
  · refine rest_orth ?_
    have := hsplit ∅ (empty_subset _)
    rw [sum_empty,sum_empty] at this
    omega

/-- In odd dimensions the smallest possible number of noncontacts is not attained. -/
theorem no_tight (hd : Odd d) (hX : Separated X) (hA : 0 < (criticalParts (N (sphereSlice X c))).card)
    (hs : (sphereSlice X c).card = d + (criticalParts (N (sphereSlice X c))).card)
    (h2 : 2 ≤ X.card - (sphereSlice X c).card)
    (he : noncontacts X ≤ (X.card - (sphereSlice X c).card + 1) *
      (criticalParts (N (sphereSlice X c))).card) : False := by
  obtain ⟨T,hT,hcard,y,F⟩ := cheap hX c hA hs
  have hc : OnSphere (sphereSlice X c) c := slice_sphere X c
  have hz := slice_subset X c
  have hZ := separated_subset hX hz
  have h1 := around_total hc hZ _ F.disj
  have hTc := card_le_card hT
  rw [card_sdiff_of_subset hz] at hTc
  rw [Nat.add_mul,one_mul] at he
  have h3 : ∑ C ∈ criticalParts (N (sphereSlice X c)), 2 ≤ ∑ C ∈ criticalParts (N (sphereSlice X c)),
      around (radial (Z := sphereSlice X c) c) C := sum_le_sum fun C hC => by
    have := around_tree hc hZ hC; have := F.two C hC; omega
  have h4 : ∑ C ∈ criticalParts (N (sphereSlice X c)), 2 * (C.card - 1) ≤
      ∑ C ∈ criticalParts (N (sphereSlice X c)),
      around (radial (Z := sphereSlice X c) c) C := sum_le_sum fun C hC => around_tree hc hZ hC
  have h5 : ∑ _C ∈ criticalParts (N (sphereSlice X c)), 2 ≤
      ∑ C ∈ criticalParts (N (sphereSlice X c)), 2 * (C.card - 1) := sum_le_sum fun C hC => by
    have := F.two C hC; omega
  rw [sum_const,smul_eq_mul] at h3 h5
  have h6 : ∀ C ∈ criticalParts (N (sphereSlice X c)), C.card = 2 := by
    have h7 : ∑ _C ∈ criticalParts (N (sphereSlice X c)), 2 =
        ∑ C ∈ criticalParts (N (sphereSlice X c)), 2 * (C.card - 1) := by
      rw [sum_const,smul_eq_mul]; omega
    intro C hC
    have := (sum_eq_sum_iff_of_le fun C hC => by have := F.two C hC; omega).mp h7 C hC
    omega
  obtain ⟨x,x',hx⟩ := Fintype.exists_pair_of_one_lt_card (α := T) (by rw [Fintype.card_coe]; omega)
  exact F.odd_absurd h6 hd x x' hx (rest_orth (by omega))

#print axioms no_five
#print axioms no_tight
end ContactProofs.PaperA
