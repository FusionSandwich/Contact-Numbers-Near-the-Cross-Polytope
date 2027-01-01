/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Data.T2

namespace ContactProofs.Search

nodes D2_2_0 "0 1 7 0 22 0 0 4 7 1 22 4 2 22 5 3 402 6 3 22 0"

noncomputable def B2_2_0 : Bool :=
  runLow (nat_lit 2) (nat_lit 2) (nat_lit 0) (nat_lit 14) (nat_lit 4) T2_3 T2_2 D2_2_0 (nat_lit 0)
checked C2_2_0 : B2_2_0

end ContactProofs.Search
