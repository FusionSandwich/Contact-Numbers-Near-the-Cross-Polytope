/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Stability
import ContactProofs.PaperA.FourCore
import ContactProofs.PaperA.AllDimensions

/-! # Proposition `pr:limit`: no tolerance above the order `d^(-3/2)` -/

open Classical Finset Filter Topology
noncomputable section
namespace ContactProofs.PaperA

/-- The tolerance of the example in dimension `m²`. -/
def limitTol (m : ℕ) : ℝ := 2 / ((Real.sqrt ((m:ℝ)^2+1) + m) * (Real.sqrt ((m:ℝ)^2+1) - 1)^2)

/-- The example: `2d+2` points in dimension `d = m²` with the core and one more short pair than
the largest number of contacts. -/
theorem tolerance_limit (m : ℕ) (hm : 4 ≤ m) (he : Even m) :
    ∃ X : Finset (E (m^2)), X.card = 2*m^2+2 ∧ Separated X ∧ ContainsCross X ∧
      IsMaxContacts (m^2) (2*m^2+2) (2*(m^2)^2) ∧ shortPairs (limitTol m) X = 2*(m^2)^2 + 1 := by
  obtain ⟨e,rfl⟩ := he
  set d := (e+e)^2 with hd
  have he2 : 2 ≤ e := by omega
  have hd1 : 1 ≤ d := by rw [hd]; nlinarith
  have hd4 : 4 ≤ d := by rw [hd]; nlinarith
  set r := capRoot d with hrd
  have hr1 : 1 < r := root_gt_one hd1
  have hr2 : r^2 = d + 1 := root_sq d
  have hdr : (d:ℝ) = (e+e)^2 := by rw [hd]; push_cast; ring
  have heR : (2:ℝ) ≤ e := by exact_mod_cast he2
  have hrm : (e:ℝ)+e < r := by nlinarith
  have ho : ¬ Values.OddSquare d := by
    rintro ⟨k,_,hk⟩
    have h1 : (2*k+1)^2 = (e+e)^2+1 := by rw [← hd, hk]; ring
    have h2 : e+e < 2*k+1 := lt_of_pow_lt_pow_left₀ 2 (by omega) (by omega)
    nlinarith
  -- the two caps
  let h := 2*(e*(e-1))+1
  obtain ⟨e',rfl⟩ : ∃ e', e = e'+1 := ⟨e-1,by omega⟩
  have hhR : (h:ℝ) = (d+2)/2 - (((e'+1:ℕ):ℝ)+(e'+1:ℕ)) := by
    simp only [h, Nat.add_sub_cancel]; rw [hdr]; push_cast; ring
  have hhd : h ≤ d := by
    simp only [h, Nat.add_sub_cancel]; rw [hd]; nlinarith
  let s := axisBlock d 0 h
  have hs : hamming s ∅ = h := by
    rw [hamming_disjoint (disjoint_empty_right _), card_empty, add_zero, block_card hhd, Nat.sub_zero]
  have hM : threshold d = (d+2)/2 - r := by
    change (r-1)^2/2 = _; linear_combination hr2/2
  have hMp := threshold_pos hd1
  have hdist : dist (cap s) (cap ∅) ^ 2 = 1 + limitTol (e'+1+(e'+1)) := by
    rw [cap_distance hd1, hs]
    have h1 : Real.sqrt (((e'+1+(e'+1) : ℕ):ℝ)^2+1) = r := by
      rw [hrd, capRoot, hdr]; push_cast; rfl
    rw [limitTol, h1, div_eq_iff hMp.ne', hM, hhR]
    have h2 : (d+2)/2 - r = (r-1)^2/2 := by linear_combination -hr2/2
    have h3 : (r - (((e'+1:ℕ):ℝ)+(e'+1:ℕ))) * (r + (((e'+1:ℕ):ℝ)+(e'+1:ℕ))) = 1 := by
      linear_combination hr2 + hdr
    have h4 : 0 < r - 1 := by linarith
    have h5 : 0 < r + (((e'+1:ℕ):ℝ)+(e'+1:ℕ)) := by positivity
    rw [h2]
    push_cast at h3 h5 ⊢
    field_simp
    linear_combination (2:ℝ) * h3 - (r + (e'+1+(e'+1))) * hr2
  have hδ0 : 0 < limitTol (e'+1+(e'+1)) := by
    have h1 : Real.sqrt (((e'+1+(e'+1) : ℕ):ℝ)^2+1) = r := by
      rw [hrd, capRoot, hdr]; push_cast; rfl
    rw [limitTol, h1]
    have h4 : 0 < r - 1 := by linarith
    positivity
  have hδ1 : limitTol (e'+1+(e'+1)) < 2 * capUnit d := by
    have h1 : Real.sqrt (((e'+1+(e'+1) : ℕ):ℝ)^2+1) = r := by
      rw [hrd, capRoot, hdr]; push_cast; rfl
    have h4 : 1 < r - 1 := by push_cast at hrm heR ⊢; linarith
    have hu : capUnit d = (r-1)⁻¹ := rfl
    rw [limitTol, h1, hu, ← div_eq_mul_inv, div_lt_div_iff_of_pos_left (by norm_num) (by positivity) (by linarith)]
    have h5 : 1 ≤ r + ((e'+1+(e'+1) : ℕ):ℝ) := by
      have : (0:ℝ) ≤ ((e'+1+(e'+1) : ℕ):ℝ) := Nat.cast_nonneg _
      linarith
    nlinarith [mul_pos (by linarith : 0 < r-1) (by linarith : 0 < r - 1 - 1)]
  set δ := limitTol (e'+1+(e'+1))
  have hne : cap s ≠ cap ∅ := fun h => by rw [h, dist_self] at hdist; norm_num at hdist; linarith
  have hnc : ∀ t : Finset (Fin d), cap t ∉ cross d := fun t ht => by
    have := cap_separated hd1 t _ ht
    rw [dist_self] at this; norm_num at this
  have hu1 : 2 * capUnit d < 1 := by
    have hu : capUnit d = (r-1)⁻¹ := rfl
    rw [hu, ← div_eq_mul_inv, div_lt_one (by linarith)]
    push_cast at hrm heR ⊢; linarith
  let Y := insert (cap ∅) (cross d)
  let X := insert (cap s) Y
  have hsY : cap s ∉ Y := by simp only [Y, mem_insert, not_or]; exact ⟨hne,hnc s⟩
  have hcap1 : 1 < dist (cap s) (cap ∅) ^ 2 := by rw [hdist]; linarith
  have hsep : Separated X := by
    have key : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y := by
      have a1 : 1 ≤ dist (cap s) (cap ∅) := (sep_sq _ _).mpr hcap1.le
      intro x hx y hy hxy
      rcases mem_insert.mp hx with rfl | hx <;> rcases mem_insert.mp hy with rfl | hy
      · exact absurd rfl hxy
      · rcases mem_insert.mp hy with rfl | hy
        · exact a1
        · exact cap_separated hd1 s _ hy
      · rcases mem_insert.mp hx with rfl | hx
        · rw [dist_comm]; exact a1
        · rw [dist_comm]; exact cap_separated hd1 s _ hx
      · rcases mem_insert.mp hx with rfl | hx <;> rcases mem_insert.mp hy with rfl | hy
        · exact absurd rfl hxy
        · exact cap_separated hd1 ∅ _ hy
        · rw [dist_comm]; exact cap_separated hd1 ∅ _ hx
        · exact cross_separated d hx hy hxy
    exact fun x hx y hy h => key x hx y hy h
  have hcon : contacts X = 2*d^2 := by
    rw [contacts_insert hsY, contacts_insert (hnc ∅), cross_contacts, degree_insert (hnc ∅), cap_degree hd1, cap_degree hd1,
      if_neg fun h => by rw [h] at hcap1; norm_num at hcap1]
    obtain ⟨a,ha⟩ : ∃ a, d = a+1 := ⟨d-1,by omega⟩
    rw [ha, Nat.add_sub_cancel]; ring
  -- the short pairs are the contacts and the two caps
  have hpole : ∀ t : Finset (Fin d), ∀ z ∈ cross d, dist (cap t) z ^ 2 ≤ 1 + δ → dist (cap t) z = 1 := by
    intro t z hz h
    rw [contact_sq]
    obtain ⟨i,rfl | rfl⟩ := mem_cross.mp hz
    · rw [(cap_axis hd1 t i).1] at h ⊢
      split at h
      · linarith
      · rw [if_neg ‹_›]
    · rw [(cap_axis hd1 t i).2] at h ⊢
      split at h
      · rw [if_pos ‹_›]
      · linarith
  have hcore : ∀ y ∈ cross d, ∀ z ∈ cross d, y ≠ z → dist y z ^ 2 ≤ 1 + δ → dist y z = 1 := by
    intro y hy z hz hyz h
    obtain ⟨⟨i,b⟩,_,rfl⟩ := mem_image.mp hy
    obtain ⟨⟨j,c⟩,_,rfl⟩ := mem_image.mp hz
    rw [contact_sq]
    rw [vertex_distance] at h ⊢
    by_cases hij : j = i
    · subst hij
      by_cases hbc : b = c
      · subst hbc; exact absurd rfl hyz
      · rw [if_pos rfl, if_neg hbc] at h; linarith
    · rw [if_neg hij]
  have hset : (X.offDiag.filter fun a => dist a.1 a.2 ^ 2 ≤ 1 + δ) =
      (X.offDiag.filter fun a => dist a.1 a.2 = 1) ∪ {(cap s,cap ∅),(cap ∅,cap s)} := by
    ext ⟨x,y⟩
    simp only [mem_filter, mem_offDiag, mem_union, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx,hy,hxy⟩,h⟩
      by_cases h1 : x = cap s ∧ y = cap ∅
      · exact Or.inr (Or.inl h1)
      by_cases h2 : x = cap ∅ ∧ y = cap s
      · exact Or.inr (Or.inr h2)
      refine Or.inl ⟨⟨hx,hy,hxy⟩,?_⟩
      have m1 : ∀ x ∈ X, (∃ t, x = cap t ∧ (t = s ∨ t = ∅)) ∨ x ∈ cross d := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact Or.inl ⟨s,rfl,Or.inl rfl⟩
        rcases mem_insert.mp hx with rfl | hx
        · exact Or.inl ⟨∅,rfl,Or.inr rfl⟩
        · exact Or.inr hx
      rcases m1 x hx with ⟨t,rfl,ht⟩ | hx' <;> rcases m1 y hy with ⟨t',rfl,ht'⟩ | hy'
      · exfalso
        rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl
        · exact hxy rfl
        · exact h1 ⟨rfl,rfl⟩
        · exact h2 ⟨rfl,rfl⟩
        · exact hxy rfl
      · exact hpole _ _ hy' h
      · rw [dist_comm] at h ⊢; exact hpole _ _ hx' h
      · exact hcore _ hx' _ hy' hxy h
    · have c1 : cap s ∈ X := mem_insert_self _ _
      have c2 : cap ∅ ∈ X := mem_insert_of_mem (mem_insert_self _ _)
      rintro (⟨h1,h2⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · exact ⟨h1,by rw [h2]; linarith⟩
      · exact ⟨⟨c1,c2,hne⟩,hdist.le⟩
      · exact ⟨⟨c2,c1,hne.symm⟩,by rw [dist_comm]; exact hdist.le⟩
  refine ⟨X,?_,hsep,⟨IsometryEquiv.refl _,?_⟩,?_,?_⟩
  · rw [card_insert_of_notMem hsY, card_insert_of_notMem (hnc ∅), cross_card]
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact mem_insert_of_mem (mem_insert_of_mem hy)
  · have := second_value hd4
    rw [twoMoreValue, if_neg ho] at this
    simpa using this
  · rw [shortPairs, hset, card_union_of_disjoint, card_pair, Nat.add_div_right _ (by norm_num)]
    · change contacts X + 1 = _
      rw [hcon]
    · intro h; exact hne (Prod.mk.inj h).1
    · rw [disjoint_left]
      rintro ⟨x,y⟩ h1 h2
      have h3 := (mem_filter.mp h1).2
      simp only [mem_insert, mem_singleton, Prod.mk.injEq] at h2 h3
      rcases h2 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rw [h3] at hcap1; norm_num at hcap1
      · rw [dist_comm, h3] at hcap1; norm_num at hcap1

/-- The tolerance is `(1+o(1)) d^(-3/2)` with `d = m²`. -/
theorem limitTol_order : Tendsto (fun m : ℕ => limitTol m * (m:ℝ)^3) atTop (𝓝 1) := by
  have h1 : Tendsto (fun m : ℕ => 1/(m:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h2 : Tendsto (fun m : ℕ => Real.sqrt (1 + (1/(m:ℝ))^2)) atTop (𝓝 1) := by
    have : Tendsto (fun m : ℕ => 1 + (1/(m:ℝ))^2) atTop (𝓝 (1 + 0^2)) := (h1.pow 2).const_add 1
    have := (Real.continuous_sqrt.tendsto _).comp this
    simpa [Function.comp_def] using this
  have h3 : Tendsto (fun m : ℕ => 2 / ((Real.sqrt (1 + (1/(m:ℝ))^2) + 1) *
      (Real.sqrt (1 + (1/(m:ℝ))^2) - 1/(m:ℝ))^2)) atTop (𝓝 (2 / ((1+1)*(1-0)^2))) :=
    tendsto_const_nhds.div ((h2.add_const 1).mul ((h2.sub h1).pow 2)) (by norm_num)
  have h4 : (2:ℝ) / ((1+1)*(1-0)^2) = 1 := by norm_num
  rw [h4] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h5 : Real.sqrt ((m:ℝ)^2+1) = m * Real.sqrt (1 + (1/(m:ℝ))^2) := by
    rw [show (m:ℝ)^2+1 = m^2 * (1 + (1/(m:ℝ))^2) by field_simp, Real.sqrt_mul (by positivity), Real.sqrt_sq hm'.le]
  rw [limitTol, h5]
  set q := Real.sqrt (1 + (1/(m:ℝ))^2)
  have h6 : m * q + m = m * (q+1) := by ring
  have h7 : m * q - 1 = m * (q - 1/m) := by field_simp
  rw [h6, h7]
  by_cases h8 : (q+1) * (q - 1/m)^2 = 0
  · rw [h8, show (m:ℝ) * (q+1) * (m * (q-1/m))^2 = m^3 * ((q+1) * (q - 1/m)^2) by ring, h8]; simp
  · rw [show (m:ℝ) * (q+1) * (m * (q-1/m))^2 = m^3 * ((q+1) * (q - 1/m)^2) by ring]
    field_simp

#print axioms tolerance_limit
#print axioms limitTol_order

end ContactProofs.PaperA
