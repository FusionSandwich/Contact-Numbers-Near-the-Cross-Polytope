/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Data.T2

namespace ContactProofs.Search

nodes D2_1_0 "0 2 3 0 1 2 1 1 0"

noncomputable def B2_1_0 : Bool :=
  runLow (nat_lit 2) (nat_lit 1) (nat_lit 0) (nat_lit 14) (nat_lit 2) T2_2 T2_1 D2_1_0 (nat_lit 0)
checked C2_1_0 : B2_1_0

end ContactProofs.Search
