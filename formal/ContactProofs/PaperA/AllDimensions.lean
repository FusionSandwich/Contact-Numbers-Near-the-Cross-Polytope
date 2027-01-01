/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.AllStatement
import ContactProofs.PaperA.FourSeven
import ContactProofs.PaperA.FirstValue
import ContactProofs.PaperA.SecondValue
import ContactProofs.Enum.Val3_8
import ContactProofs.Enum.Val3_9

/-! # The values at `2d+1`, `2d+2`, `2d+3` and `2d+4` points in every dimension

This is Theorem `th:alldims`. -/

open Classical
noncomputable section
namespace ContactProofs.PaperA

theorem ind_small {d : ℕ} (h : d < 8) : ind d = 0 := if_neg (Enum.no_odd h)

theorem all_dimensions : AllDimensions := by
  intro d k hd hk hk4
  by_cases h8 : 8 ≤ d
  · have e1 : allValue d 1 = 2*d^2-d := by unfold allValue; split <;> first | rfl | omega | simp_all
    have e2 : allValue d 2 = 2*d^2+ind d := by unfold allValue; split <;> first | rfl | omega | simp_all
    have e3 : allValue d 3 = 2*d^2+d+1+2*ind d := by unfold allValue; split <;> first | rfl | omega | simp_all
    have e4 : allValue d 4 = 2*d^2+2*d+2+4*ind d := by unfold allValue; split <;> first | rfl | omega | simp_all
    interval_cases k
    · rw [e1]; exact first_value (by omega)
    · rw [e2]; exact second_value (by omega)
    · rw [e3]
      convert three_all d (by omega) using 1
      unfold ind Values.twoDPlusThreeValue
      rw [if_neg (by omega : d ≠ 5)]
      split_ifs <;> omega
    · rw [e4]
      convert four_all h8 using 1
      unfold ind fourValue
      split_ifs <;> omega
  · have h0 : ind d = 0 := ind_small (by omega)
    have hodd := Enum.no_odd (show d < 8 by omega)
    interval_cases d <;> interval_cases k
    · exact line_one
    · exact line_two
    · change IsMaxContacts 1 5 (2*1^2+1+1+2*ind 1)
      rw [h0]; exact line_three
    · exact line_four
    · exact plane_five
    · exact PlaneSmall.plane_six
    · exact PlaneSmall.plane_seven
    · change IsMaxContacts 2 8 (2*2^2+2*2+2+4*ind 2)
      rw [h0]; exact PlaneSmall.plane_eight
    · exact first_value (by norm_num)
    · simp only [allValue,h0]; exact Enum.three_eight
    · exact Enum.three_nine
    · exact Enum.three_ten
    · exact first_value (by norm_num)
    · simp only [allValue,h0]; exact four_ten
    · simp only [allValue,h0]; exact four_eleven
    · simp only [allValue,h0]; exact Enum.four_twelve
    · exact first_value (by norm_num)
    · have := second_value (d := 5) (by norm_num)
      simpa only [allValue,h0,twoMoreValue,if_neg hodd] using this
    · exact five_thirteen
    · exact Enum.five_fourteen
    · exact first_value (by norm_num)
    · have := second_value (d := 6) (by norm_num)
      simpa only [allValue,h0,twoMoreValue,if_neg hodd] using this
    · have := three_all 6 (by norm_num)
      simpa [allValue,h0,Values.twoDPlusThreeValue,hodd] using this
    · exact Enum.six_sixteen
    · exact first_value (by norm_num)
    · have := second_value (d := 7) (by norm_num)
      simpa only [allValue,h0,twoMoreValue,if_neg hodd] using this
    · have := three_all 7 (by norm_num)
      simpa [allValue,h0,Values.twoDPlusThreeValue,hodd] using this
    · exact seven_eighteen

/-- With `2d+4` points and at most `5d+3` noncontacts the core is present if `d ≥ 9`. -/
theorem four_containment : FourContainment := by
  intro d hd X hn hX he
  by_cases h1 : d ≤ 13
  · exact Search.four_core_small (by omega) h1 hn hX he (by omega) (by omega)
  by_cases h2 : d ≤ 16
  · exact four_rank_core (by omega) h2 hn hX he
  by_cases h3 : d ≤ 25
  · exact four_middle_core (by omega) h3 hn hX he
  · exact four_large_core (by omega) hn hX he

#print axioms all_dimensions
#print axioms four_containment
end ContactProofs.PaperA
