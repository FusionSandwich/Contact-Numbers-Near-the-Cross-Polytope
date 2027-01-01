/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.CapCriterion
import ContactProofs.PaperA.HybridBounds
import ContactProofs.PaperA.HybridWindow
import ContactProofs.PaperA.ExceptionalCore

/-! # The lower bounds from the explicit configurations -/

open Classical
noncomputable section
namespace ContactProofs.PaperA

/-- Candidate value in Theorem `th:values` at the second offset. -/
def twoMoreValue (d : ℕ) : ℕ :=
  2 * d ^ 2 + (if Values.OddSquare d then 1 else 0)

/-- Theorem `th:values`, including the uniqueness clause in dimensions at least four. -/
def ExactValues : Prop :=
  (∀ d : ℕ, 3 ≤ d → IsMaxContacts d (2 * d + 1) (2 * d ^ 2 - d)) ∧
  (∀ d : ℕ, 4 ≤ d → ∀ X : Finset (E d), X.card = 2 * d + 1 → Separated X →
    (contacts X = 2 * d ^ 2 - d ↔ ∃ s : Finset (Fin d), Congruent (insert (cap s) (cross d)) X)) ∧
  (∀ d : ℕ, 4 ≤ d → IsMaxContacts d (2 * d + 2) (twoMoreValue d))

/-- Attainment in Theorem `th:values` at the second offset. -/
theorem lower_two {d : ℕ} (hd : 1 ≤ d) :
    twoMoreValue d ∈ contactCounts d (2 * d + 2) := by
  unfold twoMoreValue
  by_cases ho : Values.OddSquare d
  · rw [ite_eq_left ho]
    exact lower_touching hd ho
  · rw [ite_eq_right ho, add_zero]
    exact lower_opposite hd

/-- Attainment of the shared value in Theorem `th:three`. -/
theorem lower_three {d : ℕ} (hd : 5 ≤ d) :
    Values.twoDPlusThreeValue d ∈ contactCounts d (2 * d + 3) := by
  unfold Values.twoDPlusThreeValue
  by_cases h : d = 5
  · subst d
    rw [ite_eq_left rfl]
    exact lower_five_thirteen
  rw [ite_eq_right h]
  by_cases ho : Values.OddSquare d
  · rw [ite_eq_left ho]
    exact lower_three_odd (by omega) ho
  · rw [ite_eq_right ho]
    exact lower_three_nonintegral hd ho

/-- The construction halves of Theorems `th:values` and `th:three`. -/
def LowerBounds : Prop :=
  (∀ d : ℕ, 3 ≤ d → 2 * d ^ 2 - d ∈ contactCounts d (2 * d + 1)) ∧
  (∀ d : ℕ, 4 ≤ d → twoMoreValue d ∈ contactCounts d (2 * d + 2)) ∧
  (∀ d : ℕ, 5 ≤ d → Values.twoDPlusThreeValue d ∈ contactCounts d (2 * d + 3))

theorem lower_bounds : LowerBounds :=
  ⟨fun _ _ => lower_one (by omega), fun _ _ => lower_two (by omega),
    fun _ hd => lower_three hd⟩

#print axioms lower_two
#print axioms lower_three
#print axioms lower_bounds

end ContactProofs.PaperA
