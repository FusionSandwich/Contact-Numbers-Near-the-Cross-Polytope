/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.SectionData

/-! # Vertices off the three critical components -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {Z : Finset (E d)} {A B C : Finset Z} {i j : Z}

def remainderPoints (A B C : Finset Z) : Finset Z := univ \ (A ∪ B ∪ C)

theorem remainder_mem : i ∈ remainderPoints A B C ↔ i ∉ A ∧ i ∉ B ∧ i ∉ C := by
  simp only [remainderPoints,mem_sdiff,mem_univ,mem_union]
  tauto

theorem PairAxis.card (h : PairAxis A i) : A.card = 2 := by
  obtain ⟨k,hk,he⟩ := h.mate
  exact card_eq_two.mpr ⟨i,k,hk,he⟩

theorem remainder_card (ha : PairAxis A i) (hb : PairAxis B j)
    (hc : C ∈ criticalParts (N Z)) (hab : A ≠ B) (hac : A ≠ C) (hbc : B ≠ C) :
    (remainderPoints A B C).card = Z.card - (4 + C.card) := by
  have hd : Disjoint (A ∪ B) C := disjoint_left.mpr fun k h h' =>
    (mem_union.mp h).elim (fun h => disjoint_left.mp (crit_disjoint ha.crit hc hac) h h')
      (fun h => disjoint_left.mp (crit_disjoint hb.crit hc hbc) h h')
  rw [remainderPoints,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_coe,
    card_union_of_disjoint hd,card_union_of_disjoint (crit_disjoint ha.crit hb.crit hab),
    ha.card,hb.card]

theorem remainder_orth {c : E d} (hs : OnSphere Z c) (hz : Separated Z)
    (h : criticalParts (N Z) = {A,B,C}) (hi : i ∈ remainderPoints A B C)
    {D : Finset Z} (hd : D ∈ criticalParts (N Z)) (hj : j ∈ D) :
    ⟪radial c j,radial c i⟫ = 0 := by
  apply hs.radial_orth hz (mem_filter.mp hd).1 hj
  obtain ⟨ha,hb,hc⟩ := remainder_mem.mp hi
  rw [h,mem_insert,mem_insert,mem_singleton] at hd
  rcases hd with rfl|rfl|rfl <;> assumption

#print axioms remainder_card
end ContactProofs.PaperA
