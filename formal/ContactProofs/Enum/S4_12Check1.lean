/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.S4_12Data

/-! The graph search in dimension 4, checked by the kernel, part 1. -/

noncomputable section
namespace ContactProofs.Enum.S4_12

def e11_19_4 : Bool := kills4 11 q11_19_4.flatten && parts4 m11_19_4.flatten l11_19_4.flatten q11_19_4.flatten
checked f11_19_4 : e11_19_4


end ContactProofs.Enum.S4_12
