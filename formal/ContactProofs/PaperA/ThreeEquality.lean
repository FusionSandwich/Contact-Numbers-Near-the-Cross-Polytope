/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Values
import ContactProofs.PaperA.ThreeLarge

/-! # Containment at `2d+3` points for the budget reached by the maximizers

Section `sec:triples`: from dimension eight on, `2d+3` points with at most `4d+2` noncontacts
(at most 32 in dimension eight) contain the regular cross-polytope. -/

open Classical Matrix Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {X : Finset (E d)}

theorem three_interval_equal {d i q k : ℕ} (hd : 8 ≤ d) (hi : 3 ≤ i) (hu : i+1 ≤ d)
    (hq : d+3 ≤ i+q) (he : k ≤ 4*d+2) (h8 : d = 8 → k ≤ 32) (hb : (i+1)*q ≤ k)
    (hs : 2*d+3+i*q ≤ d+1+k+q) : i = 3 := by
  by_contra h
  by_cases h4 : i = 4
  · subst i; omega
  have hi' : 5 ≤ i := by omega
  have hx : 5*d ≤ k+6 := by
    have hl := Nat.mul_le_mul_left (i-1) hq
    have hp := Nat.mul_le_mul_left (i-5) hu
    have h1 := Nat.sub_add_cancel (show 1 ≤ i by omega)
    have h5 := Nat.sub_add_cancel hi'
    generalize i-1 = a at hl h1
    generalize i-5 = b at hp h5
    have h1' := congrArg (fun n => n*(d+3)) h1
    have h1'' := congrArg (fun n => n*(i+q)) h1
    have h5' := congrArg (fun n => n*d) h5
    have h5'' := congrArg (fun n => n*(i+1)) h5
    nlinarith only [hl,hp,hs,h1',h1'',h5',h5'']
  omega

/-- A critical section with fewer than `d` outside points is the full cross-polytope. -/
theorem three_outside (hd : 8 ≤ d) (hn : X.card = 2*d+3) (hX : Separated X)
    (he : noncontacts X ≤ 4*d+2) (h8 : d = 8 → noncontacts X ≤ 32) (hc : ¬ ContainsCross X)
    (c : E d) (hs3 : d+4 ≤ (sphereSlice X c).card) : False := by
  have hs : OnSphere (sphereSlice X c) c := slice_sphere X c
  have hzx : sphereSlice X c ⊆ X := slice_subset _ _
  have hZ := separated_subset hX hzx
  have hmax := hs.size_le hZ
  have hq : (sphereSlice X c).card-d ≤ (criticalParts (N (sphereSlice X c))).card :=
    (hs.critical_bounds hZ).1
  have hb : (X.card-(sphereSlice X c).card+1)*(criticalParts (N (sphereSlice X c))).card ≤
    noncontacts X := sphere_budget_simple hX c
  have ht : X.card+(X.card-(sphereSlice X c).card)*(criticalParts (N (sphereSlice X c))).card ≤
    d+1+noncontacts X+(criticalParts (N (sphereSlice X c))).card := dimension_budget hX c
  have hi := three_interval_equal hd (i := X.card-(sphereSlice X c).card)
    (q := (criticalParts (N (sphereSlice X c))).card)
    (by omega) (by omega) (by omega) he h8 hb (by rw [← hn]; exact ht)
  exact hc ((containsCross_iff _).mpr ⟨_,hzx,hs.full_cross hZ (by omega)⟩)

/-- The reduced distance matrix at `2d+3` points. -/
theorem level_three (hd : 8 ≤ d) (hn : X.card = 2*d+3) (hX : Separated X)
    (he : noncontacts X ≤ 4*d+2) (h8 : d = 8 → noncontacts X ≤ 32) (hc : ¬ ContainsCross X) :
    Level (d+1) (1 - N X) where
  symm i j := by rw [shift_entry,shift_entry,dist_comm]
  off i j hij := by
    have := N_nonneg X hX i j
    rw [Matrix.sub_apply,Matrix.one_apply_ne hij]
    linarith
  one := ⟨fun _ => 1,fun _ => one_pos,fun u hu => centered X u (by simpa [dotProduct] using hu)⟩
  neg := by
    by_contra! h
    have hp : (1 - N X).PosSemidef := psd_of_energy (N_hermitian X) fun u =>
      (h (fun i => |u i|) fun _ => abs_nonneg _).trans (energy_abs_le (N_nonneg X hX) u)
    obtain ⟨c,hs⟩ := common_sphere X hX (by omega) hp
    have := hs.size_le hX
    omega
  null := by
    have := nullity X
    refine le_trans ?_ this
    omega
  sphere := by
    intro y hy h0 hk
    obtain ⟨c,hz⟩ := sphere_of_support hy h0 hk
    let Z := sphereSlice X c
    have hcard : (univ.filter fun i => ((1 - N X) *ᵥ y) i ≠ 0).card + Z.card = X.card := by
      have e1 := card_filter_add_card_filter_not (s := (univ : Finset X))
        (p := fun i => ((1 - N X) *ᵥ y) i ≠ 0)
      rw [card_univ,Fintype.card_coe] at e1
      rw [← e1]
      congr 1
      have hzx : Z ⊆ X := slice_subset X c
      refine (card_bij (fun i _ => i.val) (fun i hi => ?_) (fun _ _ _ _ h => Subtype.ext h)
        fun z hzz => ⟨⟨z,hzx hzz⟩,?_,rfl⟩).symm
      · exact (hz i).mp (not_not.mp (mem_filter.mp hi).2)
      · exact mem_filter.mpr ⟨mem_univ _,not_not.mpr ((hz ⟨z,hzx hzz⟩).mpr hzz)⟩
    by_contra! hlt
    exact three_outside hd hn hX he h8 hc c (by change d+4 ≤ Z.card; omega)

/-- Dimensions eight and nine: the verified enumeration at levels nine and ten leaves no
graph with this few edges. -/
theorem three_core_small (hd : 8 ≤ d) (hd' : d ≤ 9) (hn : X.card = 2*d+3) (hX : Separated X)
    (he : noncontacts X ≤ 4*d+2) (h8 : d = 8 → noncontacts X ≤ 32) : ContainsCross X := by
  by_contra hc
  have h1 := level_three hd hn hX he h8 hc
  let e : Fin (2*d+3) ≃ X :=
    (finCongr (by rw [Fintype.card_coe,hn])).trans (Fintype.equivFin X).symm
  let G : SimpleGraph (Fin (2*d+3)) :=
    { Adj := fun i j => i ≠ j ∧ (1 - N X) (e i) (e j) ≠ 0
      symm := ⟨fun i j h => ⟨h.1.symm,by rw [h1.symm]; exact h.2⟩⟩
      loopless := ⟨fun i h => h.1 rfl⟩ }
  have ht : Search.tot G = 2 * noncontacts X := by
    rw [← deg_noncontacts hX,← Equiv.sum_comp e]
    refine sum_congr rfl fun i _ => ?_
    rw [deg_eq]
    refine card_bij (fun j _ => e j) (fun j hj => ?_) (fun _ _ _ _ h => e.injective h) fun x hx => ?_
    · have := Search.mem_nbr.mp hj
      exact mem_nb.mpr ⟨fun h => this.1 (e.injective h).symm,this.2⟩
    · obtain ⟨a,b⟩ := mem_nb.mp hx
      exact ⟨e.symm x,Search.mem_nbr.mpr ⟨fun h => a (by rw [h]; simp),by simpa using b⟩,by simp⟩
  have hred : Search.Reduced (d+1) G := fun _ => ⟨_,h1.reindex e,fun i j => Iff.rfl⟩
  obtain ⟨k,H,hR,h4,-⟩ := Search.finish _ G
  have hH := hR.reduced (by omega) hred
  have hk := hR.le
  have h2 := hR.tot
  have : d = 8 ∨ d = 9 := by omega
  rcases this with rfl | rfl
  · have h5 := Search.tot_four h4
    have h6 := h8 rfl
    have := (Search.end9 hH h4 (by omega) (by omega)).2.1
    omega
  · have h5 := Search.tot_four h4
    exact Search.end10 hH h4 (by omega) (by omega)

/-- Containment at the budget reached by the maximizers. -/
theorem three_core_equal (hd : 8 ≤ d) (hn : X.card = 2*d+3) (hX : Separated X)
    (he : noncontacts X ≤ 4*d+2) (h8 : d = 8 → noncontacts X ≤ 32) : ContainsCross X := by
  by_cases hd' : d ≤ 9
  · exact three_core_small hd hd' hn hX he h8
  have hr : Reaches X (d+4) := by
    apply reaches_of_not_deep (t := 1)
    intro hp
    have := hp.cost hX (d-2) (by decide) (by omega)
    omega
  obtain ⟨Y,hy,hy',hc⟩ := hr
  obtain ⟨c,hc⟩ := extract_center hX hy (by omega) hc
  by_contra hno
  exact three_outside hd hn hX he h8 hno c (hy'.trans (card_le_card hc))

#print axioms three_core_equal

end ContactProofs.PaperA
