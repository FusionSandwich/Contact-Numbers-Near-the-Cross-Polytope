/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Data.T2

namespace ContactProofs.Search

nodes D2_3_0 "0 1 f 0 443 0 0 2 b 1 443 f 2 443 0 0 8 9 3 8803 d 4 8043 b 4 10023 a 3 823 e 4 443 f 5 443 c 3
443 8 6 443 0 0 5 b 7 823 9 8 443 f 9 443 d 7 443 e a 443 0"

noncomputable def B2_3_0 : Bool :=
  runLow (nat_lit 2) (nat_lit 3) (nat_lit 0) (nat_lit 14) (nat_lit 11) T2_4 T2_3 D2_3_0 (nat_lit 0)
checked C2_3_0 : B2_3_0

end ContactProofs.Search
