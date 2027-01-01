/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FirstValue
import ContactProofs.PaperA.SecondValue

/-! # Theorem `th:values` -/

namespace ContactProofs.PaperA

theorem exact_values : ExactValues :=
  ⟨fun _ hd => first_value hd,fun _ hd => first_unique hd,fun _ hd => second_value hd⟩

#print axioms exact_values

end ContactProofs.PaperA
