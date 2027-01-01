/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import Mathlib

/-!
# Definitions

Separated sets, contacts and the contact number. The statements of the theorems are
`def ... : Prop` in the files of the folder `PaperA`, and `theorems.txt` lists each one with
the name of its proof.
-/

open scoped BigOperators RealInnerProductSpace
open Classical

namespace ContactProofs

/-! ## Definitions -/

/-- Euclidean space of dimension `d`. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Different points are at distance at least one. -/
def Separated {d : ℕ} (X : Finset (E d)) : Prop :=
  (X : Set (E d)).Pairwise fun x y => 1 ≤ dist x y

/-- Number of contacts at `x`. -/
noncomputable def degree {d : ℕ} (X : Finset (E d)) (x : E d) : ℕ :=
  (X.filter fun y => dist x y = 1).card

/-- Number of unordered pairs at distance one. -/
noncomputable def contacts {d : ℕ} (X : Finset (E d)) : ℕ :=
  (X.offDiag.filter fun p => dist p.1 p.2 = 1).card / 2

/-- The contact counts of the separated sets of `n` points in dimension `d`. -/
def contactCounts (d n : ℕ) : Set ℕ :=
  {e | ∃ X : Finset (E d), X.card = n ∧ Separated X ∧ contacts X = e}

/-- `f_d(n) = m`. -/
def IsMaxContacts (d n m : ℕ) : Prop := IsGreatest (contactCounts d n) m

/-- `f_d(n)` as a function. -/
noncomputable def maxContacts (d n : ℕ) : ℕ := sSup (contactCounts d n)

/-! ## Values -/

namespace Values

def line : Prop := ∀ n : ℕ, 1 ≤ n → IsMaxContacts 1 n (n - 1)

def simplex : Prop := ∀ d n : ℕ, 1 ≤ d → 1 ≤ n → n ≤ d + 1 → IsMaxContacts d n (n.choose 2)

def bipyramid : Prop := ∀ d : ℕ, 1 ≤ d → IsMaxContacts d (d + 2) ((d + 2).choose 2 - 1)

def strip : Prop := ∀ d k : ℕ, 3 ≤ d → 3 ≤ k → k ≤ d →
  IsMaxContacts d (d + k) ((d + k).choose 2 - k)

def stripPlane : Prop := IsMaxContacts 2 5 7

/-- At least `n - d` pairs do not touch. -/
def nearClique : Prop := ∀ d n : ℕ, 1 ≤ d → d + 3 ≤ n → ∀ X : Finset (E d),
  X.card = n → Separated X → contacts X + (n - d) ≤ n.choose 2

/-- `d + 1` is an odd square larger than one. -/
def OddSquare (d : ℕ) : Prop := ∃ m : ℕ, 1 ≤ m ∧ d = 4 * m * (m + 1)

noncomputable def twoDPlusThreeValue (d : ℕ) : ℕ :=
  if d = 5 then 57 else if OddSquare d then 2 * d ^ 2 + d + 3 else 2 * d ^ 2 + d + 1

def twoDPlusThree : Prop := ∀ d : ℕ, 5 ≤ d →
  IsMaxContacts d (2 * d + 3) (twoDPlusThreeValue d)

def eleven : Prop := IsMaxContacts 4 11 37
def f5_14 : Prop := IsMaxContacts 5 14 64
def f5_15 : Prop := IsMaxContacts 5 15 71
def f5_16 : Prop := IsMaxContacts 5 16 80
def f6_16 : Prop := IsMaxContacts 6 16 89
def f6_17 : Prop := IsMaxContacts 6 17 100
def f6_18 : Prop := IsMaxContacts 6 18 112

/-- Each contact survives `n - 2` of the `n` deletions of one point. -/
def deletion : Prop := ∀ d n U : ℕ, 3 ≤ n →
  (∀ e ∈ contactCounts d (n - 1), e ≤ U) → ∀ e ∈ contactCounts d n, e ≤ n * U / (n - 2)

/-- The trace bound at sixteen points. -/
def traceSixteen : Prop :=
  (∀ e ∈ contactCounts 5 15, e ≤ 71) → ∀ e ∈ contactCounts 5 16, e ≤ 80

/-- Gluing two extremal sets. -/
def glue : Prop := ∀ d a b p q : ℕ, 1 ≤ d → 1 ≤ a → 1 ≤ b →
  p ∈ contactCounts d a → q ∈ contactCounts d b → ∃ e ∈ contactCounts d (a + b), p + q + 1 ≤ e

end Values

end ContactProofs
