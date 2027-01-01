/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Data.T2
import ContactProofs.Search.Data.T3

namespace ContactProofs.Search

nodes D3_4_0 "0 1 1f 0 8864 0 0 5 1d 1 101043 1e 1 9043 1b 1 219001 1f 2 8864 17 1 311001 0 0 1 1f 3 8864 0 1 1
1 1a 2 0 40 0 0 1 1 1 1c 2 0 20 0 0 0 2 17 4 8864 1f 5 8864 0 0 1 1f 6 8864 0 1 0 0 e 2 0 60 0 0 5
9 8 1a 2 0 60 6 0 7 1 2 823 6 2 e 2 0 80 6 6 7 1 2 823 6 4 e 2 0 80 0 0 0 2 17 1 8864 1f 7 8864 0
3 d 9 1c 2 0 80 d 5 1c 2 0 80 b 9 1a 2 0 80 1 1f 8 8864 0"

noncomputable def B3_4_0 : Bool :=
  runLow (nat_lit 3) (nat_lit 4) (nat_lit 1) (nat_lit 20) (nat_lit 9) T3_5 T2_4 D3_4_0 (nat_lit 0)
checked C3_4_0 : B3_4_0

end ContactProofs.Search
