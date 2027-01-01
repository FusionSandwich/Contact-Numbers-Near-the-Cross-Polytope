/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Statements

/-! # Counting the three coordinate choices in the path case -/

open Classical Finset
namespace ContactProofs.PaperA

/-- Four or more points require a repetition. If the default choice
cannot repeat and at most one of the others can, all three must occur. -/
theorem three_choices {α : Type*} [DecidableEq α] {O A B C : Finset α}
    (hn : 4 ≤ O.card) (hs : O ⊆ A ∪ B ∪ C) (ha : A.card ≤ 1)
    (hb : B.card ≤ 2) (hc : C.card ≤ 2) (hbc : ¬ (1 < B.card ∧ 1 < C.card)) :
    O.card = 4 ∧ A.Nonempty ∧ (1 < B.card ∨ 1 < C.card) := by
  have hu := card_le_card hs
  have h₁ := card_union_le (A ∪ B) C
  have h₂ := card_union_le A B
  rw [← card_pos]
  omega

/-- At most two points can have a fixed path choice if repetition
forces opposite first signs. -/
theorem two_sign_bound {α : Type*} (s : α → ℝ) {T : Finset α}
    (hs : ∀ x ∈ T, s x = 1 ∨ s x = -1)
    (hi : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → s x ≠ s y) : T.card ≤ 2 := by
  have h : Set.InjOn s (↑T : Set α) := by
    intro x hx y hy he
    by_contra hn
    exact hi _ hx _ hy hn he
  have hsub : T.image s ⊆ ({1,-1} : Finset ℝ) := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    simpa only [mem_insert,mem_singleton] using hs x hx
  have hc := card_le_card hsub
  rw [card_image_of_injOn h] at hc
  norm_num at hc
  exact hc

#print axioms three_choices
#print axioms two_sign_bound
end ContactProofs.PaperA
