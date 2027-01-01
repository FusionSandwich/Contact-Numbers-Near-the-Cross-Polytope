/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Statements

/-! # First facts about contact counts -/

open scoped BigOperators
open Classical

namespace ContactProofs

theorem contacts_le_choose {d : ℕ} (X : Finset (E d)) : contacts X ≤ X.card.choose 2 := by
  unfold contacts
  have h : (X.offDiag.filter fun p => dist p.1 p.2 = 1).card ≤ X.card * (X.card - 1) := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.offDiag_card, Nat.mul_sub_one]
  rw [Nat.choose_two_right]
  exact Nat.div_le_div_right h

theorem contactCounts_bddAbove (d n : ℕ) : BddAbove (contactCounts d n) :=
  ⟨n.choose 2, by rintro e ⟨X, rfl, -, rfl⟩; exact contacts_le_choose X⟩

/-- An attained maximum is the value of `maxContacts`. -/
theorem IsMaxContacts.eq {d n m : ℕ} (h : IsMaxContacts d n m) : maxContacts d n = m :=
  h.csSup_eq

end ContactProofs
