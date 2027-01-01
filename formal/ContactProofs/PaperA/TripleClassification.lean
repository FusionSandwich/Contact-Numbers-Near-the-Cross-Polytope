/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.TripleModels
import ContactProofs.PaperA.ThreeEquality
import ContactProofs.PaperA.Stability

/-! # Theorem `th:triples`: the complete list at `2d+3` points from dimension eight -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d l : ℕ} {X : Finset (E d)}

/-- The free coordinate of a companion does not vanish. -/
theorem hybridU_ne_zero (hd : 2 ≤ d) (k : ℕ) : hybridU d k ≠ 0 := by
  intro h
  have h1 := u_mul_den hd k
  rw [h,zero_mul] at h1
  have h2 := root_sq d
  set r := capRoot d
  let m : ℤ := (d:ℤ) + 1 - 2*k
  have h3 : delta d k = (m:ℝ) - r := by
    simp only [delta,m]
    push_cast
    ring
  rw [h3] at h1
  have h4 : 2*(m:ℝ)*r = (m:ℝ)^2 + 1 := by nlinarith
  have h5 : 4*(m:ℝ)^2*((d:ℝ)+1) = ((m:ℝ)^2+1)^2 := by
    rw [← h4,← h2]
    ring
  have h6 : 4*m^2*((d:ℤ)+1) = (m^2+1)^2 := by exact_mod_cast h5
  have h7 : m^2 * (4*((d:ℤ)+1) - m^2 - 2) = 1 := by linear_combination h6
  have h8 : m^2 = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h7 with h | h
    · exact h
    · nlinarith [sq_nonneg m]
  rw [h8] at h7
  have : (2:ℤ) ≤ d := by exact_mod_cast hd
  omega

/-- A second cap touching the same companion has the same mask size and avoids the free axis. -/
theorem second_cap (hd : 5 ≤ d) (ho : ¬ Values.OddSquare d) (e : Fin d) (t : Finset (Fin d))
    (h : dist (hybrid e ⌊threshold d⌋₊) (cap t) = 1) :
    e ∉ t ∧ t.card = ⌊threshold d⌋₊ := by
  have hd2 : 2 ≤ d := by omega
  obtain ⟨ha,hu⟩ := (hybrid_sign_count (k := ⌊threshold d⌋₊) hd).mpr ⟨ho,rfl⟩
  have hform : ∀ k, hybrid e k = site (profile e (hybridT d k) (hybridU d k)) := fun _ => rfl
  have hn := hybrid_norm hd2 e ⌊threshold d⌋₊
  by_cases he : e ∈ t
  swap
  · exact ⟨he,(profile_unique hd he ha hu hn h).2.1⟩
  exfalso
  have hflip : signed (Equiv.refl (Fin d)) {e} (hybrid e ⌊threshold d⌋₊) =
      site (profile e (hybridT d ⌊threshold d⌋₊) (-hybridU d ⌊threshold d⌋₊)) := by
    rw [hform,signed_site]
    apply congrArg site
    funext i
    by_cases hi : i = e <;> simp [profile,hi]
  have hcap : signed (Equiv.refl (Fin d)) {e} (cap t) = cap (t.erase e) := by
    rw [flip_cap]
    congr 1
    ext i
    by_cases hi : i = e
    · subst hi; simp [he]
    · simp [hi]
  rw [← (signed (Equiv.refl (Fin d)) {e}).isometry.dist_eq,hflip,hcap] at h
  have hn' : (∑ i, profile e (hybridT d ⌊threshold d⌋₊) (-hybridU d ⌊threshold d⌋₊) i ^ 2) =
      1 + 2 * hybridT d ⌊threshold d⌋₊ := by
    rw [← hn]
    apply sum_congr rfl
    intro i _
    by_cases hi : i = e <;> simp [profile,hybridVector,hi]
  obtain ⟨_,hk,heq⟩ := profile_unique hd (notMem_erase e t) ha (by rwa [abs_neg]) hn' h
  rw [hk] at heq
  have h1 := congrArg (fun x : E d => x e) heq
  simp only [hybrid,site_apply,profile,hybridVector,if_true] at h1
  have r0 : Real.sqrt 2 ≠ 0 := by positivity
  rw [div_left_inj' r0] at h1
  exact hybridU_ne_zero hd2 ⌊threshold d⌋₊ (by linarith)

/-- A companion and its cap in normal form, with one common sign change. -/
theorem companion_frame (hd : 5 ≤ d) (s : Finset (Fin d)) {y : E d} (hy : OneMiss y)
    (ht : dist y (cap s) = 1) : ∃ (m : Finset (Fin d)) (e : Fin d),
      signed (Equiv.refl _) m y = hybrid e ⌊threshold d⌋₊ := by
  obtain ⟨v,e,rfl,ha,hl,hh⟩ := hy.coords (by omega)
  obtain ⟨m,u,he,hu,hz,hn⟩ := orient_hybrid v s e hl hh
  have hg := (signed (Equiv.refl (Fin d)) m).isometry.dist_eq (site v) (cap s)
  rw [hz,flip_cap,ht] at hg
  obtain ⟨_,hk,hform⟩ := profile_unique hd he ha hu hn hg
  exact ⟨m,e,by rw [hz,hform,hk]⟩

/-- The displayed core and three added points. -/
theorem triple_of_core (hd : 8 ≤ d) (h : AtThree X) (hc : cross d ⊆ X) :
    ∃ l x y z, TripleModel l x y z ∧ Congruent (triple x y z) X := by
  obtain ⟨hn,hX,hk⟩ := h
  have hd1 : 1 ≤ d := by omega
  have hrefl : (cross d).image (IsometryEquiv.refl (E d)) = cross d := image_id
  have hf : (cross d).image (IsometryEquiv.refl (E d)) ⊆ X := by rw [hrefl]; exact hc
  have hO : (X \ cross d).card = 3 := by rw [card_sdiff_of_subset hc,hn,cross_card]; omega
  have hsep : ∀ x ∈ X \ cross d, ∀ z ∈ cross d, 1 ≤ dist x z := fun x hx z hz =>
    hX (mem_sdiff.mp hx).1 (hc hz) fun he => (mem_sdiff.mp hx).2 (he ▸ hz)
  have hall : ∀ x y z, x ∈ X \ cross d → y ∈ X \ cross d → z ∈ X \ cross d → x ≠ y → x ≠ z →
      y ≠ z → triple x y z = X := by
    intro x y z hx hy hz hxy hxz hyz
    have h1 : ({x,y,z} : Finset (E d)) = X \ cross d := by
      apply eq_of_subset_of_card_le
      · intro w hw
        simp only [mem_insert,mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> assumption
      · rw [hO,card_eq_three.mpr ⟨x,y,z,hxy,hxz,hyz,rfl⟩]
    rw [← union_sdiff_of_subset hc,← h1]
    ext w
    simp only [triple,completion,mem_insert,mem_union,mem_singleton]
    tauto
  have hchoose := three_choose hd1
  have hv : contacts X = if Values.OddSquare d then 2*d^2+d+3 else 2*d^2+d+1 := by
    rw [hk,Values.twoDPlusThreeValue,if_neg (by omega : d ≠ 5)]
  by_cases ho : Values.OddSquare d
  · rw [if_pos ho] at hv
    have he : noncontacts X = 4*d := by rw [noncontacts,hn,hchoose,hv]; omega
    obtain ⟨T,hT,htouch,hdeg,hcount⟩ := outside_survivors hc d (fun x hx hu => by
      have h1 := (cross_bound hd1 (hsep x (mem_sdiff.mpr ⟨hx,hu⟩))).1
      have h2 := degree_add_misses (cross d) x
      rw [cross_card] at h2
      omega)
    have hcore : noncontacts (cross d) = d := by
      have := core_cost hd1 (IsometryEquiv.refl (E d))
      rwa [hrefl] at this
    have h9 : X.card - (cross d).card = 3 := by rw [hn,cross_card]; omega
    rw [h9,hcore,he] at hcount
    have hTe : T = X \ cross d := eq_of_subset_of_card_le hT (by rw [hO]; omega)
    obtain ⟨x,y,z,hxy,hxz,hyz,hTT⟩ := card_eq_three.mp (hTe ▸ hO : T.card = 3)
    have hx : x ∈ T := by rw [hTT]; simp
    have hy : y ∈ T := by rw [hTT]; simp
    have hz : z ∈ T := by rw [hTT]; simp
    have hcap : ∀ w ∈ T, ∃ s, w = cap s := by
      intro w hw
      apply (cross_bound hd1 (hsep w (hT hw))).2.mp
      have h1 := hdeg w hw
      have h2 := degree_add_misses (cross d) w
      rw [cross_card] at h2
      omega
    obtain ⟨s,rfl⟩ := hcap x hx
    obtain ⟨t,rfl⟩ := hcap y hy
    obtain ⟨u,rfl⟩ := hcap z hz
    refine ⟨0,_,_,_,Or.inl ⟨rfl,ho,s,t,u,rfl,rfl,rfl,htouch _ hx _ hy hxy,htouch _ hx _ hz hxz,
      htouch _ hy _ hz hyz⟩,?_⟩
    rw [hall _ _ _ (hT hx) (hT hy) (hT hz) hxy hxz hyz]
    exact Congruent.refl _
  · rw [if_neg ho] at hv
    have he : noncontacts X = 4*d+2 := by rw [noncontacts,hn,hchoose,hv]; omega
    have hsurv := many_survivors (j := 3) hd1 hn hX ho (IsometryEquiv.refl (E d)) hf (by omega)
    dsimp only at hsurv
    obtain ⟨_,hC,T,hT,hcard,hmiss⟩ := hsurv
    have hsmall := hmiss.small many_triangle hd ho hX (IsometryEquiv.refl (E d)) hf hT
      (card_pos.mp (by omega))
    rw [hrefl] at hC hT hcard hmiss
    have hC2 : (addedCaps X (cross d)).card = 2 := by omega
    have hT1 : T.card = 1 := by omega
    obtain ⟨x,y,hxy,hCe⟩ := card_eq_two.mp hC2
    obtain ⟨z,hTe⟩ := card_eq_one.mp hT1
    have hxC : x ∈ addedCaps X (cross d) := by rw [hCe]; simp
    have hyC : y ∈ addedCaps X (cross d) := by rw [hCe]; simp
    have hzT : z ∈ T := by rw [hTe]; simp
    obtain ⟨hx,hxd⟩ := mem_filter.mp hxC
    obtain ⟨hy,hyd⟩ := mem_filter.mp hyC
    obtain ⟨hzX,hzu⟩ := mem_sdiff.mp (hT hzT)
    have hz : z ∈ X \ cross d := mem_sdiff.mpr ⟨hzX,fun h => hzu (mem_union_left _ h)⟩
    have hzC : z ∉ addedCaps X (cross d) := fun h => hzu (mem_union_right _ h)
    obtain ⟨s,rfl⟩ := (cross_bound hd1 (hsep x hx)).2.mp hxd
    obtain ⟨t,rfl⟩ := (cross_bound hd1 (hsep y hy)).2.mp hyd
    have hzs := hmiss.2.2 z hzT _ hxC
    have hzt := hmiss.2.2 z hzT _ hyC
    have hone : OneMiss z := ⟨hsep z hz,hmiss.2.1 z hzT⟩
    obtain ⟨m,e,hm⟩ := companion_frame (by omega) s hone hzs
    let f := signed (Equiv.refl (Fin d)) m
    have h1 := f.isometry.dist_eq z (cap s)
    have h2 := f.isometry.dist_eq z (cap t)
    have h3 := f.isometry.dist_eq (cap s) (cap t)
    have h4 : 1 ≤ dist (cap s) (cap t) := hX (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 hxy
    simp only [f] at h1 h2 h3
    rw [hm,flip_cap,hzs] at h1
    rw [hm,flip_cap,hzt] at h2
    rw [flip_cap,flip_cap] at h3
    obtain ⟨a1,a2⟩ := second_cap (by omega) ho e _ h1
    obtain ⟨b1,b2⟩ := second_cap (by omega) ho e _ h2
    rw [← h3,cap_sep_iff hd1] at h4
    set s' := (m \ s) ∪ (s \ m)
    set t' := (m \ t) ∪ (t \ m)
    have h5 := hamming_inter s' t'
    obtain ⟨l,hl⟩ : ∃ l, hamming s' t' = 2*l := ⟨s'.card - (s' ∩ t').card,by omega⟩
    have h6 : threshold d < 2*l := by
      have h7 : threshold d ≤ ((2*l : ℕ) : ℝ) := by rw [← hl]; exact h4
      push_cast at h7
      refine lt_of_le_of_ne h7 fun he => ho ?_
      exact (threshold_integral hd1).mp ⟨2*l,by rw [he]; push_cast; ring⟩
    refine ⟨l,_,_,_,Or.inr ⟨ho,h6,e,s',t',a1,b1,a2,b2,hl,rfl,rfl,rfl⟩,?_⟩
    have h8 := triple_map _ (signed_cross (Equiv.refl (Fin d)) m) (cap s) (cap t) z
    rw [flip_cap,flip_cap,hm,hall _ _ _ hx hy hz hxy (fun h => hzC (h ▸ hxC))
      (fun h => hzC (h ▸ hyC))] at h8
    exact h8.symm

/-- Every arrangement attaining the value at `2d+3` occurs in the list. -/
theorem triple_exhaustive (hd : 8 ≤ d) (h : AtThree X) : ∃ l, HasTriple l X := by
  have hc : ContainsCross X := by
    have h1 := three_choose (show 1 ≤ d by omega)
    have h2 := h.2.2
    rw [Values.twoDPlusThreeValue,if_neg (by omega : d ≠ 5)] at h2
    refine three_core_equal hd h.1 h.2.1 ?_ ?_
    · rw [noncontacts,h.1,h1]
      split at h2 <;> omega
    · intro h8
      have ho : Values.OddSquare d := ⟨1,le_rfl,by omega⟩
      rw [if_pos ho] at h2
      rw [noncontacts,h.1,h1]
      omega
  obtain ⟨f,hf⟩ := hc
  have hg : Congruent X (X.image f.symm) := ⟨f.symm,rfl⟩
  have hsub : cross d ⊆ X.image f.symm := by
    intro x hx
    exact mem_image.mpr ⟨f x,hf (mem_image_of_mem f hx),f.symm_apply_apply x⟩
  obtain ⟨l,x,y,z,hm,hh⟩ := triple_of_core hd (h.transport hg) hsub
  exact ⟨l,x,y,z,hm,hh.trans hg.symm⟩

/-! ### Rigidity -/

theorem TripleModel.rigid (hd : 5 ≤ d) {x y z : E d} (h : TripleModel l x y z) :
    Rigid (triple x y z) := by
  have hd1 : 1 ≤ d := by omega
  have key : (∀ u : E d, (∀ w ∈ cross d, dist x w = 1 → ⟪x - w, u⟫ = 0) → u = 0) ∧
      (∀ u : E d, (∀ w ∈ cross d, dist y w = 1 → ⟪y - w, u⟫ = 0) → u = 0) ∧
      (∀ u : E d, (∀ w ∈ cross d, dist z w = 1 → ⟪z - w, u⟫ = 0) →
        (dist z x = 1 → ⟪z - x, u⟫ = 0) → u = 0) := by
    rcases h with ⟨_,_,s,t,u,rfl,rfl,rfl,_⟩ | ⟨ho,_,e,s,t,he,_,hs,_,_,rfl,rfl,rfl⟩
    · exact ⟨cap_fixed hd1 s,cap_fixed hd1 t,fun w hw _ => cap_fixed hd1 u w hw⟩
    · refine ⟨cap_fixed hd1 s,cap_fixed hd1 t,fun w hw hc => ?_⟩
      have h1 := hybrid_contact (show 2 ≤ d by omega) e s he
      rw [hs] at h1
      exact hybrid_fixed (by omega) (floor_window hd ho) e s he hs w hw (hc h1)
  obtain ⟨hx,hy,hz⟩ := key
  intro v hv
  have hsub : completion x y ⊆ triple x y z := subset_insert _ _
  obtain ⟨b,W,hW,he⟩ := completion_rigid (show 3 ≤ d by omega) hx (fun u hu _ => hy u hu) v
    fun a ha c hc => hv a (hsub ha) c (hsub hc)
  have hm := hv.sub_trivial b W hW
  refine ⟨b,W,hW,?_⟩
  intro w hw
  rcases mem_insert.mp hw with rfl | hw
  · apply sub_eq_zero.mp
    have h0 : ∀ a ∈ completion x y, v a - (b + W a) = 0 := fun a ha => by rw [he a ha,sub_self]
    have hcr : cross d ⊆ completion x y := (subset_insert _ _).trans (subset_insert _ _)
    apply hz
    · intro a ha hc
      have := hm w (mem_insert_self _ _) a (hsub (hcr ha)) hc
      simp only [h0 a (hcr ha),sub_zero] at this
      exact this
    · intro hc
      have hxm : x ∈ completion x y := mem_insert_of_mem (mem_insert_self _ _)
      have := hm w (mem_insert_self _ _) x (hsub hxm) hc
      simp only [h0 x hxm,sub_zero] at this
      exact this
  · exact he w hw

/-! ### The theorem -/

/-- A maximizer at the third offset. -/
def MaximizesThree (X : Finset (E d)) : Prop :=
  X.card = 2*d+3 ∧ Separated X ∧ IsMaxContacts d (2*d+3) (contacts X)

theorem maximizesThree_iff (hd : 8 ≤ d) : MaximizesThree X ↔ AtThree X := by
  have hm := three_large hd
  constructor
  · rintro ⟨hn,hs,h⟩
    exact ⟨hn,hs,le_antisymm (hm.2 h.1) (h.2 hm.1)⟩
  · rintro ⟨hn,hs,he⟩
    exact ⟨hn,hs,by rw [he]; exact hm⟩

theorem triple_count (d : ℕ) : (tripleIndices d).card =
    if Values.OddSquare d then 1 else (⌊threshold d⌋₊ + 1) / 2 := by
  unfold tripleIndices
  split
  · simp
  · rw [Nat.card_Ioc]; omega

/-- Theorem `th:triples`: in every dimension `d ≥ 8` each maximizer at `2d+3` contains exactly one
regular unit-edge cross-polytope; the maximizers fall into one congruence class for each index;
the number of classes is one if the threshold is integral and otherwise half of its integral part,
rounded up; each is infinitesimally rigid; and the contact maximum is linearly stable. -/
def TripleClassification : Prop := ∀ d : ℕ, 8 ≤ d →
  (∀ X : Finset (E d), MaximizesThree X → ∃! S : Finset (E d), S ⊆ X ∧ Congruent (cross d) S) ∧
  (∀ X : Finset (E d), MaximizesThree X ↔ ∃ l ∈ tripleIndices d, HasTriple l X) ∧
  (∀ l ∈ tripleIndices d, ∃ X : Finset (E d), HasTriple l X) ∧
  (∀ k l : ℕ, ∀ X Y : Finset (E d), HasTriple k X → HasTriple l Y → (Congruent X Y ↔ k = l)) ∧
  (tripleIndices d).card = (if Values.OddSquare d then 1 else (⌊threshold d⌋₊ + 1) / 2) ∧
  (∀ X : Finset (E d), MaximizesThree X → Rigid X) ∧
  Stable d (2*d+3) (Values.twoDPlusThreeValue d)

theorem triple_classification : TripleClassification := by
  intro d hd
  have hrigid : ∀ X : Finset (E d), AtThree X → Rigid X := by
    intro X hX
    obtain ⟨l,x,y,z,hm,hc⟩ := triple_exhaustive hd hX
    exact (hm.rigid (by omega)).congruent hc
  refine ⟨?_,?_,fun l hl => realize_triple (by omega) hl,?_,triple_count d,
    fun X hX => hrigid X ((maximizesThree_iff hd).mp hX),
    stable_of_rigid (n := 2*d+2) (three_large hd) fun X h1 h2 h3 => hrigid X ⟨h1,h2,h3⟩⟩
  · intro X hX
    have hX := (maximizesThree_iff hd).mp hX
    obtain ⟨l,x,y,z,hm,hc⟩ := triple_exhaustive hd hX
    have hcc : ContainsCross X := hc.core ((containsCross_iff _).mpr
      ⟨_,(subset_insert _ _).trans ((subset_insert _ _).trans (subset_insert _ _)),
        Congruent.refl _⟩)
    obtain ⟨S,hS,f,rfl⟩ := (containsCross_iff X).mp hcc
    refine ⟨_,⟨hS,f,rfl⟩,?_⟩
    rintro S' ⟨hS',g,rfl⟩
    exact triple_core_unique (by omega) hX g f hS' hS
  · intro X
    rw [maximizesThree_iff hd]
    constructor
    · intro h
      obtain ⟨l,hl⟩ := triple_exhaustive hd h
      have hl' := hl
      obtain ⟨x,y,z,hm,_⟩ := hl'
      exact ⟨l,hm.index (by omega),hl⟩
    · rintro ⟨l,_,x,y,z,hm,hc⟩
      exact (hm.atThree (by omega)).transport hc
  · rintro k l X Y ⟨x,y,z,hm,hc⟩ ⟨x',y',z',hm',hc'⟩
    constructor
    · intro h
      exact triple_index_unique (by omega) hm hm' (hc.trans (h.trans hc'.symm))
    · rintro rfl
      exact hc.symm.trans ((triple_model_congruent (by omega) hm hm').trans hc')

#print axioms triple_classification

end ContactProofs.PaperA
