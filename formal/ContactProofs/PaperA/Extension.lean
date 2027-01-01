/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.TripleClassification
import ContactProofs.PaperA.FiveThirteen

/-! # Exact one-point extension gains of the maximizers at the second offset (Proposition `th:extension`) -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d k : ℕ} {X Y : Finset (E d)}

/-- `g` is the largest number of new contacts from adding one separated point to `X`. -/
def ExtensionGain (X : Finset (E d)) (g : ℕ) : Prop :=
  IsGreatest {m | ∃ x : E d, (∀ y ∈ X, 1 ≤ dist x y) ∧ degree X x = m} g

theorem ExtensionGain.transport {g : ℕ} (h : ExtensionGain X g) (c : Congruent X Y) : ExtensionGain Y g := by
  obtain ⟨f,rfl⟩ := c
  obtain ⟨⟨x,h1,h2⟩,h3⟩ := h
  refine ⟨⟨f x,fun y hy => ?_,by rw [degree_isometry]; exact h2⟩,?_⟩
  · obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    rw [f.dist_eq]; exact h1 z hz
  · rintro m ⟨w,h4,rfl⟩
    refine h3 ⟨f.symm w,fun y hy => ?_,?_⟩
    · have := h4 (f y) (mem_image_of_mem f hy)
      rwa [← f.dist_eq, f.apply_symm_apply]
    · rw [← degree_isometry f X, f.apply_symm_apply]

/-- New contacts with a completion of the cross-polytope. -/
theorem completion_degree {x y z : E d} (hx : ∀ a ∈ cross d, 1 ≤ dist x a) (hy : ∀ a ∈ cross d, 1 ≤ dist y a)
    (hxy : 1 ≤ dist x y) : degree (completion x y) z =
      degree (cross d) z + (if dist z x = 1 then 1 else 0) + if dist z y = 1 then 1 else 0 := by
  have h1 : x ∉ cross d := fun h => by have := hx x h; rw [dist_self] at this; norm_num at this
  have h2 : y ∉ insert x (cross d) := by
    intro h
    rcases mem_insert.mp h with h | h
    · rw [h, dist_self] at hxy; norm_num at hxy
    · have := hy y h; rw [dist_self] at this; norm_num at this
  unfold degree completion
  rw [filter_insert, filter_insert]
  have h3 : x ∉ (cross d).filter fun y => dist z y = 1 := fun h => h1 (mem_filter.mp h).1
  have h4 : ∀ s ⊆ insert x (cross d), y ∉ s := fun s hs h => h2 (hs h)
  split_ifs with ha hb hb
  · rw [card_insert_of_notMem (h4 _ (insert_subset_insert _ (filter_subset _ _))), card_insert_of_notMem h3]
  · rw [card_insert_of_notMem (h4 _ ((filter_subset _ _).trans (subset_insert _ _)))]
  · rw [card_insert_of_notMem h3]
  · rfl

theorem completion_away {x y z : E d} (h : ∀ a ∈ cross d, 1 ≤ dist z a) (hx : 1 ≤ dist z x) (hy : 1 ≤ dist z y) :
    ∀ a ∈ completion x y, 1 ≤ dist z a := by
  intro a ha
  rcases mem_insert.mp ha with rfl | ha
  · exact hy
  rcases mem_insert.mp ha with rfl | ha
  · exact hx
  · exact h a ha

/-- A cap separated from two given caps. -/
theorem exists_third_cap (hd : 5 ≤ d) (s t : Finset (Fin d)) : ∃ u : Finset (Fin d),
    threshold d ≤ hamming u s ∧ threshold d ≤ hamming u t := by
  let D := (s \ t) ∪ (t \ s)
  obtain ⟨A,hA,hAc⟩ := exists_subset_card_eq (show D.card / 2 ≤ D.card from Nat.div_le_self _ _)
  let F := A ∪ Dᶜ
  let u := (s \ F) ∪ (F \ s)
  have h1 : (u \ s) ∪ (s \ u) = F := by
    ext i; simp only [u, mem_union, mem_sdiff]; tauto
  have h2 : (u \ t) ∪ (t \ u) = (D \ A) ∪ Dᶜ := by
    ext i
    have : i ∈ A → i ∈ D := fun h => hA h
    simp only [u, F, D, mem_union, mem_sdiff, mem_compl] at this ⊢
    tauto
  have hD : D.card ≤ d := by have := card_le_univ D; rwa [Fintype.card_fin] at this
  have hC : Dᶜ.card = d - D.card := by rw [card_compl, Fintype.card_fin]
  have h3 : hamming u s = D.card/2 + (d - D.card) := by
    rw [hamming, h1, card_union_of_disjoint, hAc, hC]
    rw [disjoint_left]; intro i hi hi'; exact (mem_compl.mp hi') (hA hi)
  have h4 : hamming u t = (D.card - D.card/2) + (d - D.card) := by
    rw [hamming, h2, card_union_of_disjoint, card_sdiff_of_subset hA, hAc, hC]
    rw [disjoint_left]; intro i hi hi'; exact (mem_compl.mp hi') (mem_sdiff.mp hi).1
  have h5 : threshold d ≤ (d/2 : ℕ) := by
    have h6 := threshold_lt_half (show 1 ≤ d by omega)
    rcases Nat.even_or_odd' d with ⟨m,hm | hm⟩
    · have : d/2 = m := by omega
      rw [this]
      have : (d:ℝ) = 2*m := by exact_mod_cast hm
      linarith
    · have : d/2 = m := by omega
      rw [this, threshold_eq]
      have h7 : (d:ℝ) = 2*m+1 := by exact_mod_cast hm
      have h8 : (3/2:ℝ) ≤ capRoot d := by
        unfold capRoot
        refine Real.le_sqrt_of_sq_le ?_
        have : (5:ℝ) ≤ d := by exact_mod_cast hd
        norm_num; linarith
      rw [h7]
      linarith
  refine ⟨u,h5.trans ?_,h5.trans ?_⟩
  · rw [h3]; exact_mod_cast (by omega : d/2 ≤ D.card/2 + (d - D.card))
  · rw [h4]; exact_mod_cast (by omega : d/2 ≤ (D.card - D.card/2) + (d - D.card))

/-- A common companion of two caps occurs only at an even Hamming distance at most twice the mask size. -/
theorem companion_parity (hd : 5 ≤ d) (ho : ¬ Values.OddSquare d) {s t : Finset (Fin d)} {z : E d} (hz : OneMiss z)
    (h1 : dist z (cap s) = 1) (h2 : dist z (cap t) = 1) :
    Even (hamming s t) ∧ hamming s t ≤ 2 * ⌊threshold d⌋₊ := by
  obtain ⟨m,e,hm⟩ := companion_frame hd s hz h1
  have key : ∀ u, dist z (cap u) = 1 → e ∉ ((m \ u) ∪ (u \ m)) ∧ ((m \ u) ∪ (u \ m)).card = ⌊threshold d⌋₊ := by
    intro u hu
    refine second_cap hd ho e _ ?_
    rw [← hm, ← flip_cap, (signed (Equiv.refl (Fin d)) m).dist_eq]; exact hu
  have h3 := (key s h1).2
  have h4 := (key t h2).2
  have h5 := hamming_inter ((m \ s) ∪ (s \ m)) ((m \ t) ∪ (t \ m))
  have h6 : hamming ((m \ s) ∪ (s \ m)) ((m \ t) ∪ (t \ m)) = hamming s t := by
    unfold hamming; congr 1
    ext i; simp only [mem_union, mem_sdiff]; tauto
  rw [h6, h3, h4] at h5
  exact ⟨⟨⌊threshold d⌋₊ - (((m \ s) ∪ (s \ m)) ∩ ((m \ t) ∪ (t \ m))).card,by omega⟩,by omega⟩

/-- Proposition `th:extension`. The index `k` is the Hamming distance of the two caps, or zero for a
cap with a companion, or `d+1` for the exceptional set in dimension five. -/
theorem extension_gains (hd : 5 ≤ d) (h : HasType k X) : ExtensionGain X
    (if k = d+1 then 7 else if Values.OddSquare d then d+2 else
      if k = 0 ∨ (Even k ∧ k ≤ 2 * ⌊threshold d⌋₊) then d+1 else d) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  rcases h with ⟨x₀,y₀,hm,hc⟩ | ⟨hk,he⟩
  swap
  · rw [if_pos hk]
    obtain ⟨h5,hc⟩ := he
    subst h5
    obtain ⟨h1,h2⟩ := seventh
    exact ExtensionGain.transport ⟨h2,fun m ⟨x,h3,h4⟩ => h4 ▸ h1 x h3⟩ hc
  have hkd : k ≤ d := hm.le
  rw [if_neg (by omega)]
  -- it suffices to treat one model of this type
  suffices hs : ∃ x y, PairModel k x y ∧ ExtensionGain (completion x y)
      (if Values.OddSquare d then d+2 else if k = 0 ∨ (Even k ∧ k ≤ 2 * ⌊threshold d⌋₊) then d+1 else d) by
    obtain ⟨x,y,h1,h2⟩ := hs
    exact h2.transport ((model_congruent hd h1 hm).trans hc)
  have hbound : ∀ z : E d, (∀ a ∈ cross d, 1 ≤ dist z a) → degree (cross d) z ≤ d := fun z hz => (cross_bound hd1 hz).1
  have hmiss : ∀ z : E d, (∀ a ∈ cross d, 1 ≤ dist z a) → (∃ s, z = cap s) ∨ OneMiss z ∨ degree (cross d) z + 2 ≤ d := by
    intro z hz
    obtain ⟨h1,h2⟩ := cross_bound hd1 hz
    by_cases h3 : degree (cross d) z = d
    · exact Or.inl (h2.mp h3)
    · by_cases h4 : degree (cross d) z = d - 1
      · exact Or.inr (Or.inl ⟨hz,h4⟩)
      · right; right; omega
  have hsub : ∀ {x y z : E d}, (∀ a ∈ completion x y, 1 ≤ dist z a) → ∀ a ∈ cross d, 1 ≤ dist z a := fun h a ha =>
    h a (mem_insert_of_mem (mem_insert_of_mem ha))
  by_cases ho : Values.OddSquare d
  · rw [if_pos ho]
    obtain ⟨s,t,u,h1,h2,h3⟩ := touching_masks ho
    have hst : hamming s t = k := by
      rcases hm with ⟨hk,_⟩ | ⟨_,h,_⟩
      · exact_mod_cast ((cap_contact_iff hd1 s t).mp h1).symm.trans (hk.2.2 ho)
      · exact absurd ho h
    have hci : CapIndex d k := by
      rcases hm with ⟨hk,_⟩ | ⟨_,h,_⟩
      · exact hk
      · exact absurd ho h
    have hx := cap_separated hd1 s
    have hy := cap_separated hd1 t
    refine ⟨cap s,cap t,Or.inl ⟨hci,s,t,hst,rfl,rfl⟩,⟨cap u,?_,?_⟩,?_⟩
    · exact completion_away (cap_separated hd1 u) h2.ge h3.ge
    · rw [completion_degree hx hy h1.ge, cap_degree hd1, if_pos h2, if_pos h3]
    · rintro m ⟨z,hz,rfl⟩
      rw [completion_degree hx hy h1.ge]
      have := hbound z (hsub hz)
      split_ifs <;> omega
  rw [if_neg ho]
  have hw := floor_window hd ho
  have h2h : 2 * ⌊threshold d⌋₊ < d := by
    have h1 := threshold_lt_half hd1
    have : (2 * ⌊threshold d⌋₊ : ℝ) < d := by linarith [hw.2]
    exact_mod_cast this
  have hpos : 1 ≤ ⌊threshold d⌋₊ := Nat.le_floor (by push_cast; exact (threshold_gt_one hd).le)
  -- caps never touch
  have hnc := no_cap_contact hd1 ho
  have hdeg := fun e : Fin d => hybrid_degree hd2 hw e
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [if_pos (Or.inl rfl)]
    obtain ⟨e,s,t,he,hf,hs,ht,hh⟩ := mask_pair (d := d) (h := ⌊threshold d⌋₊) le_rfl (by omega)
    have hx := cap_separated hd1 s
    have hy := hybrid_separated hd2 hw e
    have h3 := hybrid_contact hd2 e s he
    have h4 := hybrid_contact hd2 e t hf
    rw [hs] at h3
    rw [ht] at h4
    have hst : 1 ≤ dist (cap t) (cap s) := by
      rw [dist_comm, cap_sep_iff hd1, hh]
      have : (1:ℝ) ≤ ⌊threshold d⌋₊ := by exact_mod_cast hpos
      push_cast; linarith [hw.1]
    have hxy : 1 ≤ dist (cap s) (hybrid e ⌊threshold d⌋₊) := by rw [dist_comm]; exact h3.ge
    refine ⟨cap s,hybrid e ⌊threshold d⌋₊,Or.inr ⟨rfl,ho,e,s,he,hs,rfl,by rw [hs]⟩,⟨cap t,?_,?_⟩,?_⟩
    · exact completion_away (cap_separated hd1 t) hst (by rw [dist_comm]; exact h4.ge)
    · rw [completion_degree hx hy hxy, cap_degree hd1, if_neg (hnc _ _), dist_comm, if_pos h4]
    · rintro m ⟨z,hz,rfl⟩
      rw [completion_degree hx hy hxy]
      rcases hmiss z (hsub hz) with ⟨u,rfl⟩ | h5 | h5
      · rw [cap_degree hd1, if_neg (hnc _ _)]
        split_ifs <;> omega
      · rw [h5.2]; split_ifs <;> omega
      · split_ifs <;> omega
  have hci : CapIndex d k := by
    rcases hm with ⟨hk,_⟩ | ⟨h,_⟩
    · exact hk
    · omega
  by_cases hev : Even k ∧ k ≤ 2 * ⌊threshold d⌋₊
  · rw [if_pos (Or.inr hev)]
    obtain ⟨⟨l,hl⟩,hle⟩ := hev
    obtain ⟨e,s,t,he,hf,hs,ht,hh⟩ := mask_pair (d := d) (h := ⌊threshold d⌋₊) (l := l) (by omega) (by omega)
    have hst : hamming s t = k := by omega
    have hx := cap_separated hd1 s
    have hy := cap_separated hd1 t
    have hxy : 1 ≤ dist (cap s) (cap t) := by rw [cap_sep_iff hd1, hst]; exact hci.2.1
    have h3 := hybrid_contact hd2 e s he
    have h4 := hybrid_contact hd2 e t hf
    rw [hs] at h3
    rw [ht] at h4
    refine ⟨cap s,cap t,Or.inl ⟨hci,s,t,hst,rfl,rfl⟩,⟨hybrid e ⌊threshold d⌋₊,?_,?_⟩,?_⟩
    · exact completion_away (hybrid_separated hd2 hw e) h3.ge h4.ge
    · rw [completion_degree hx hy hxy, hdeg, if_pos h3, if_pos h4]; omega
    · rintro m ⟨z,hz,rfl⟩
      rw [completion_degree hx hy hxy]
      rcases hmiss z (hsub hz) with ⟨u,rfl⟩ | h5 | h5
      · rw [cap_degree hd1, if_neg (hnc _ _), if_neg (hnc _ _)]; omega
      · rw [h5.2]; split_ifs <;> omega
      · split_ifs <;> omega
  · rw [if_neg (by rintro (h | h); exacts [by omega,hev h])]
    obtain ⟨s,t,hst,_⟩ := cap_pair_at hd1 hci.1 hci.2.1
    obtain ⟨u,h1,h2⟩ := exists_third_cap hd s t
    have hx := cap_separated hd1 s
    have hy := cap_separated hd1 t
    have hxy : 1 ≤ dist (cap s) (cap t) := by rw [cap_sep_iff hd1, hst]; exact hci.2.1
    refine ⟨cap s,cap t,Or.inl ⟨hci,s,t,hst,rfl,rfl⟩,⟨cap u,?_,?_⟩,?_⟩
    · exact completion_away (cap_separated hd1 u) ((cap_sep_iff hd1 _ _).mpr h1) ((cap_sep_iff hd1 _ _).mpr h2)
    · rw [completion_degree hx hy hxy, cap_degree hd1, if_neg (hnc _ _), if_neg (hnc _ _)]; omega
    · rintro m ⟨z,hz,rfl⟩
      rw [completion_degree hx hy hxy]
      rcases hmiss z (hsub hz) with ⟨v,rfl⟩ | h5 | h5
      · rw [cap_degree hd1, if_neg (hnc _ _), if_neg (hnc _ _)]; omega
      · rw [h5.2]
        by_cases ha : dist z (cap s) = 1 <;> by_cases hb : dist z (cap t) = 1
        · exact absurd (hst ▸ companion_parity hd ho h5 ha hb) hev
        all_goals simp only [ha, hb, if_true, if_false]; omega
      · split_ifs <;> omega

#print axioms extension_gains
end ContactProofs.PaperA
