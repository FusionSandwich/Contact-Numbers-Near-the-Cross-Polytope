/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.ManyOdd
import ContactProofs.PaperA.ManyMisses
import ContactProofs.PaperA.HybridBounds

/-! # Attainment of the quadratic range from the sign-word lemma -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d j : ℕ}

theorem many_lower_small (hd : 5 ≤ d) (hj : 1 ≤ j) (hu : j ≤ 3)
    (ho : ¬ Values.OddSquare d) : manyValue d j ∈ contactCounts d (2*d+j) := by
  have hd1 : 1 ≤ d := by omega
  have he := core_plus_two hd1
  rw [manyValue,manyLoss,if_neg ho,if_pos hu]
  interval_cases j
  · have h : 2*d*(d-1)+1*d+Nat.choose 1 2-(1-1) = 2*d^2-d := by
      rw [show Nat.choose 1 2 = 0 by decide,one_mul]
      omega
    rw [h]
    exact lower_one hd1
  · have h : 2*d*(d-1)+2*d+Nat.choose 2 2-(2-1) = 2*d^2 := by
      rw [show Nat.choose 2 2 = 1 by decide]
      omega
    rw [h]
    exact lower_opposite hd1
  · have h : 2*d*(d-1)+3*d+Nat.choose 3 2-(3-1) = 2*d^2+d+1 := by
      rw [show Nat.choose 3 2 = 3 by decide]
      omega
    rw [h]
    exact lower_three_nonintegral hd ho

theorem many_lower_of (hsign : ManySigns) (hj : 1 ≤ j) (hd : 900*(j+2)^2 ≤ d) :
    manyValue d j ∈ contactCounts d (2*d+j) := by
  by_cases ho : Values.OddSquare d
  · exact many_lower_odd hsign hj hd ho
  · by_cases h : j ≤ 3
    · exact many_lower_small (by nlinarith) hj h ho
    · exact many_lower_misses hsign (by omega) hd ho

#print axioms many_lower_small
#print axioms many_lower_of

end ContactProofs.PaperA
