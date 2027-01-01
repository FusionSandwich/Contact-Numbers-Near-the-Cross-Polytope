/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Data.T4
import ContactProofs.Search.Data.T5

namespace ContactProofs.Search

nodes D5_5_0 "0 1 3f 0 110c85 0"

noncomputable def B5_5_0 : Bool :=
  runLow (nat_lit 5) (nat_lit 5) (nat_lit 3) (nat_lit 36) (nat_lit 1) T5_6 T4_5 D5_5_0 (nat_lit 0)
checked C5_5_0 : B5_5_0

end ContactProofs.Search
