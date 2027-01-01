/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Next.Eleven
import ContactProofs.PaperA.FourTen
import ContactProofs.Values.Line
import ContactProofs.Values.Plane

/-! # Values in dimension one and the cases supplied by the value library -/

noncomputable section
namespace ContactProofs.PaperA

theorem line_one : IsMaxContacts 1 (2*1+1) 2 := Values.line_proof 3 (by decide)
theorem line_two : IsMaxContacts 1 (2*1+2) 3 := Values.line_proof 4 (by decide)
theorem line_three : IsMaxContacts 1 (2*1+3) 4 := Values.line_proof 5 (by decide)
theorem line_four : IsMaxContacts 1 (2*1+4) 5 := Values.line_proof 6 (by decide)

theorem plane_five : IsMaxContacts 2 (2*2+1) 7 := Values.stripPlane_proof

theorem four_eleven : IsMaxContacts 4 (2*4+3) 37 := Values.eleven_proof fun _ he => four_ten.2 he

#print axioms line_four
#print axioms plane_five
#print axioms four_eleven

end ContactProofs.PaperA
