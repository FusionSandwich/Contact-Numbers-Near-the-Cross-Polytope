/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.CoreClassification
import ContactProofs.PaperA.ListDistinct
import ContactProofs.PaperA.Containment
import ContactProofs.PaperA.SecondValue

/-! # Theorem `th:list` -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {X : Finset (E d)}

/-- A maximizer at the second offset in the original shared definitions. -/
def MaximizesTwo (X : Finset (E d)) : Prop :=
  X.card = 2*d+2 ∧ Separated X ∧ IsMaxContacts d (2*d+2) (contacts X)

theorem maximizesTwo_iff (hd : 5 ≤ d) : MaximizesTwo X ↔ AtValue X := by
  have hm := second_value (show 4 ≤ d by omega)
  constructor
  · rintro ⟨hn,hs,h⟩
    exact ⟨hn,hs,le_antisymm (hm.2 h.1) (h.2 hm.1)⟩
  · rintro ⟨hn,hs,he⟩
    exact ⟨hn,hs,by rw [he]; exact hm⟩

/-- Containment reduces the necessity direction to the two exterior
points, except for one additional congruence class in dimension five. -/
theorem list_exhaustive (hd : 5 ≤ d) (h : AtValue X) : ∃ k, HasType k X := by
  have he : noncontacts X ≤ 3*d+1 := by
    rw [noncontacts,h.1,choose_two_offset,h.2.2,twoMoreValue]
    omega
  rcases containment d hd X h.1 h.2.1 he with hc | hexc
  · exact core_classification hd h hc
  · exact ⟨d+1,Or.inr ⟨rfl,hexc⟩⟩

/-- The indices are Hamming distances, zero for the hybrid, and d+1
for the exceptional set. Every index occurs and each is one full
congruence class of maximizers. -/
def Classification : Prop :=
  (∀ d : ℕ, 5 ≤ d →
    (∀ X : Finset (E d), MaximizesTwo X ↔ ∃ k ∈ typeIndices d, HasType k X) ∧
    (∀ k ∈ typeIndices d, ∃ X : Finset (E d), HasType k X) ∧
    (∀ k l : ℕ, ∀ X Y : Finset (E d), HasType k X → HasType l Y →
      (Congruent X Y ↔ k = l)) ∧
    ((typeIndices d).card = if Values.OddSquare d then 1
      else d - ⌊threshold d⌋₊ + 1 + (if d = 5 then 1 else 0))) ∧
  (typeIndices 5).card = 6 ∧ ¬ ContainsCross exceptional

theorem classification : Classification := by
  refine ⟨?_,type_count_five,exceptional_no_cross⟩
  intro d hd
  refine ⟨?_,fun _ hk => realize_type hd hk,
    fun _ _ _ _ h g => type_congruent hd h g,type_count hd⟩
  intro X
  rw [maximizesTwo_iff hd]
  constructor
  · intro h
    obtain ⟨k,hk⟩ := list_exhaustive hd h
    exact ⟨k,hk.index hd,hk⟩
  · rintro ⟨_,_,h⟩
    exact h.atValue hd

#print axioms list_exhaustive
#print axioms classification

end ContactProofs.PaperA
