/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.S5_14Data

/-! The graph search in dimension 5, checked by the kernel, part 1. -/

noncomputable section
namespace ContactProofs.Enum.S5_14

def e12_18_4 : Bool := Fast.both (kills 5 12 q12_18_4.flatten) (parts m12_18_4.flatten l12_18_4.flatten q12_18_4.flatten)
checked f12_18_4 : e12_18_4


end ContactProofs.Enum.S5_14
