/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Definitions
import ContactProofs.PaperA.Distance
import ContactProofs.PaperA.Threshold

/-! # Statements for the quadratic range (end of Section `sec:general`) -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

open Filter Topology

/-- The loss from the complete extension bound in the general range. -/
def manyLoss (d j : ℕ) : ℕ :=
  if Values.OddSquare d then 0 else if j ≤ 3 then j-1 else j

def manyValue (d j : ℕ) : ℕ :=
  2*d*(d-1) + j*d + j.choose 2 - manyLoss d j

def QuadraticContainment : Prop :=
  ∀ j d : ℕ, 1 ≤ j → 900*(j+2)^2 ≤ d → ∀ X : Finset (E d),
    X.card = 2*d+j → Separated X → noncontacts X < (j+2)*(d-1) → ContainsCross X

def ManyValues : Prop :=
  ∀ j d : ℕ, 1 ≤ j → 900*(j+2)^2 ≤ d →
    IsMaxContacts d (2*d+j) (manyValue d j)

def ViolatesContainment (d j : ℕ) : Prop :=
  ∃ X : Finset (E d), X.card = 2*d+j ∧ Separated X ∧
    noncontacts X < (j+2)*(d-1) ∧ ¬ ContainsCross X

/-- The denominator j√j is j to the power 3/2 on the positive integers. -/
def ManyCounterexamples : Prop :=
  ∃ d j : ℕ → ℕ, (∀ i, 1 ≤ j i ∧ ViolatesContainment (d i) (j i)) ∧
    Tendsto j atTop atTop ∧
    Tendsto (fun i => (d i : ℝ) / ((j i : ℝ) * Real.sqrt (j i))) atTop (𝓝 (1/2))

/-- The three assertions at the end of Section `sec:general`. -/
def MorePoints : Prop := QuadraticContainment ∧ ManyValues ∧ ManyCounterexamples

/-- The additional equality examples in Corollary `cor:j`. -/
def BudgetEquality : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∀ D : ℕ, ∃ d : ℕ, D ≤ d ∧ 900*(j+2)^2 ≤ d ∧
    ∃ X : Finset (E d), X.card = 2*d+j ∧ Separated X ∧
      noncontacts X = (j+2)*(d-1) ∧ ¬ ContainsCross X

def GeneralCorollary : Prop := QuadraticContainment ∧ BudgetEquality

end ContactProofs.PaperA
