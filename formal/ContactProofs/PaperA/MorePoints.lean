/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.ManyLower
import ContactProofs.PaperA.ManyUpper
import ContactProofs.PaperA.Triangle
import ContactProofs.PaperA.MoreCounterexamples

/-! # The quadratic range, reduction to quadratic containment and sign words -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

/-- The upper bound uses the triangle obstruction. The lower bound
uses the equal-distance sign words. -/
theorem many_values_of (hcontain : QuadraticContainment) (hsign : ManySigns) :
    ManyValues := by
  intro j d hj hd
  refine ⟨many_lower_of hsign hj hd,?_⟩
  rintro _ ⟨X,hn,hX,rfl⟩
  exact many_upper_of hcontain many_triangle hj hd hn hX

/-- The two outstanding inputs are explicit here. -/
theorem more_points_of (hcontain : QuadraticContainment) (hsign : ManySigns) :
    MorePoints :=
  ⟨hcontain,many_values_of hcontain hsign,many_counterexamples⟩

#print axioms many_values_of
#print axioms more_points_of

end ContactProofs.PaperA
