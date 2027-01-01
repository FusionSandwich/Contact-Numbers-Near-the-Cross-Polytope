/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Signs
import ContactProofs.PaperA.MorePoints
import ContactProofs.PaperA.EqualityBudget
import ContactProofs.PaperA.UniqueCore

/-! # General values and counterexamples after the sign construction -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

/-- Attainment of the quadratic range, for both kinds of threshold. -/
theorem many_lower {j d : ℕ} (hj : 1 ≤ j) (hd : 900*(j+2)^2 ≤ d) :
    manyValue d j ∈ contactCounts d (2*d+j) :=
  many_lower_of many_signs hj hd

theorem budget_equality : BudgetEquality := budget_equality_of many_signs

theorem general_corollary_of (h : QuadraticContainment) : GeneralCorollary :=
  ⟨h,budget_equality⟩

theorem more_points_of_containment (h : QuadraticContainment) : MorePoints :=
  more_points_of h many_signs

#print axioms many_lower
#print axioms budget_equality
#print axioms more_points_of_containment

end ContactProofs.PaperA
