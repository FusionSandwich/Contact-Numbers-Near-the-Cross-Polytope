/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.S6_16Data

/-! The graph search in dimension 6, checked by the kernel, part 1. -/

noncomputable section
namespace ContactProofs.Enum.S6_16

def e13_18_4 : Bool := Fast.both (kills 6 13 q13_18_4.flatten) (parts m13_18_4.flatten l13_18_4.flatten q13_18_4.flatten)
checked f13_18_4 : e13_18_4


end ContactProofs.Enum.S6_16
