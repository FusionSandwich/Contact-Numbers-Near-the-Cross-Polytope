/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Seven

/-! # Value and equality at the first offset of Theorem `th:values` -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ}

theorem first_value (hd : 3 ≤ d) : IsMaxContacts d (2*d+1) (2*d^2-d) := by
  refine ⟨lower_one (by omega),?_⟩
  rintro _ ⟨X,hn,hX,rfl⟩
  by_cases h : d = 3
  · subst d
    exact upper_three_seven hX hn
  by_cases he : 2*d^2-d ≤ contacts X
  · exact (first_value_upper (by omega) hX hn he).1.le
  · exact le_of_not_ge he

theorem first_unique (hd : 4 ≤ d) (X : Finset (E d)) (hn : X.card = 2*d+1)
    (hX : Separated X) :
    contacts X = 2*d^2-d ↔ ∃ s : Finset (Fin d), Congruent (insert (cap s) (cross d)) X := by
  constructor
  · intro h
    exact (first_value_upper hd hX hn h.ge).2
  · rintro ⟨s,hs⟩
    exact hs.contacts_eq.trans (one_cap_spec (by omega) s).2.2

#print axioms first_value
#print axioms first_unique
end ContactProofs.PaperA
