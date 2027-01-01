/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.PairTransform
import ContactProofs.PaperA.GeneralReduction

/-! # The quadratic range at the end of Section `sec:general`, and Corollary `cor:j` -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

theorem general_corollary : GeneralCorollary :=
  general_corollary_of quadratic_containment

theorem many_values : ManyValues :=
  many_values_of quadratic_containment many_signs

theorem more_points : MorePoints :=
  more_points_of_containment quadratic_containment

#print axioms general_corollary
#print axioms many_values
#print axioms more_points

end ContactProofs.PaperA
