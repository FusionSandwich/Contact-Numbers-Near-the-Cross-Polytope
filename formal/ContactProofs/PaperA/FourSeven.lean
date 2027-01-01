/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Values
import ContactProofs.Next.NineLower
import ContactProofs.PaperA.FourTrees
import ContactProofs.PaperA.SmallDims
import ContactProofs.PaperA.PlaneSmall
import ContactProofs.Enum.Val3_10
import ContactProofs.Enum.Val4
import ContactProofs.Enum.Val5
import ContactProofs.Enum.Val6

/-! # Eighteen points in dimension seven, and the value at `2d+4` points in every dimension -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

/-- Eighteen points of `ℝ⁷` containing the core. -/
theorem seven_with_core {X : Finset (E 7)} (hn : X.card = 18) (hX : Separated X)
    (hc : ContainsCross X) : contacts X ≤ 116 := by
  obtain ⟨f,hf⟩ := hc
  set S := (cross 7).image f with hS
  have hs : S.card = 14 := (card_image_of_injective _ f.injective).trans (cross_card 7)
  obtain ⟨x,hx⟩ : (X \ S).Nonempty := card_pos.mp (by rw [card_sdiff_of_subset hf]; omega)
  have hxX := (mem_sdiff.mp hx).1
  have h1 := (ext_degree (by norm_num) hX f hf hx).1
  have h2 : contacts X = contacts (X.erase x) + degree (X.erase x) x := by
    conv_lhs => rw [← insert_erase hxX]
    exact contacts_insert (notMem_erase x X)
  have h3 : (X.erase x).card = 17 := by rw [card_erase_of_mem hxX,hn]
  have h4 : contacts (X.erase x) ≤ 106 := by
    have := (three_all 7 (by norm_num)).2 ⟨X.erase x,h3,separated_subset hX (erase_subset _ _),rfl⟩
    have ho : ¬ Values.OddSquare 7 := Enum.no_odd (by norm_num)
    simpa [Values.twoDPlusThreeValue,ho] using this
  have h5 : degree (X.erase x) x ≤ degree S x + (X \ S).card - 1 := by
    have : (X.erase x).filter (fun y => dist x y = 1) ⊆
        S.filter (fun y => dist x y = 1) ∪ (X \ S).erase x := by
      intro y hy
      obtain ⟨a,b⟩ := mem_filter.mp hy
      obtain ⟨a1,a2⟩ := mem_erase.mp a
      by_cases h : y ∈ S
      · exact mem_union_left _ (mem_filter.mpr ⟨h,b⟩)
      · exact mem_union_right _ (mem_erase.mpr ⟨a1,mem_sdiff.mpr ⟨a2,h⟩⟩)
    have h6 := (card_le_card this).trans (card_union_le _ _)
    rw [card_erase_of_mem hx] at h6
    have : 0 < (X \ S).card := card_pos.mpr ⟨x,hx⟩
    unfold degree
    omega
  have h6 : (X \ S).card = 4 := by rw [card_sdiff_of_subset hf]; omega
  change degree S x ≤ 7 at h1
  omega

/-- The largest number of contacts of eighteen points in dimension seven. -/
theorem seven_eighteen : IsMaxContacts 7 18 117 := by
  refine ⟨Next.lower7_18,?_⟩
  rintro k ⟨X,hn,hX,rfl⟩
  by_contra! he
  have h1 : noncontacts X ≤ 35 := by
    rw [noncontacts,hn]
    have : Nat.choose 18 2 = 153 := by decide
    omega
  have := seven_with_core hn hX
    (Search.four_core_small (d := 7) (by norm_num) (by norm_num) hn hX (by omega) (fun _ => h1) (by omega))
  omega

/-- The value at `2d+4` points for every `d ≥ 8`. -/
theorem four_all (hd : 8 ≤ d) : IsMaxContacts d (2*d+4) (fourValue d) := by
  by_cases h : d ≤ 13
  · exact Search.four_eight hd h
  · exact four_fourteen (by omega)

/-- The value at `2d+4` points in every dimension. -/
def fourMax (d : ℕ) : ℕ :=
  if d = 1 then 5 else if d = 2 then 14 else if d = 3 then 25 else if d = 4 then 42 else
    if d = 5 then 64 else if d = 6 then 89 else if d = 7 then 117 else fourValue d

theorem four_every (d : ℕ) (hd : 1 ≤ d) : IsMaxContacts d (2*d+4) (fourMax d) := by
  by_cases h : 8 ≤ d
  · have : fourMax d = fourValue d := by
      unfold fourMax
      rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
        if_neg (by omega),if_neg (by omega)]
    rw [this]
    exact four_all h
  · interval_cases d
    · exact line_four
    · exact PlaneSmall.plane_eight
    · exact Enum.three_ten
    · exact Enum.four_twelve
    · exact Enum.five_fourteen
    · exact Enum.six_sixteen
    · exact seven_eighteen

#print axioms four_every
end ContactProofs.PaperA
