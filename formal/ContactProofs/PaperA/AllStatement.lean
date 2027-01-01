/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Definitions
import ContactProofs.PaperA.Distance

/-! # Statements in every dimension -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

/-- One if `d+1` is an odd square larger than one, and zero otherwise. -/
def ind (d : ℕ) : ℕ := if Values.OddSquare d then 1 else 0

/-- The formulas and the twelve exceptional values. -/
def allValue : ℕ → ℕ → ℕ
  | 1, 1 => 2 | 2, 1 => 7
  | 1, 2 => 3 | 2, 2 => 9
  | 2, 3 => 12 | 3, 3 => 21 | 5, 3 => 57
  | 1, 4 => 5 | 3, 4 => 25 | 5, 4 => 64 | 6, 4 => 89 | 7, 4 => 117
  | d, 1 => 2*d^2-d
  | d, 2 => 2*d^2+ind d
  | d, 3 => 2*d^2+d+1+2*ind d
  | d, 4 => 2*d^2+2*d+2+4*ind d
  | _, _ => 0

def AllDimensions : Prop :=
  ∀ d k : ℕ, 1 ≤ d → 1 ≤ k → k ≤ 4 → IsMaxContacts d (2*d+k) (allValue d k)

/-- Containment of the cross-polytope at `2d+4` points. -/
def FourContainment : Prop :=
  ∀ d : ℕ, 9 ≤ d → ∀ X : Finset (E d), X.card = 2*d+4 → Separated X →
    noncontacts X ≤ 5*d+3 → ContainsCross X

end ContactProofs.PaperA
