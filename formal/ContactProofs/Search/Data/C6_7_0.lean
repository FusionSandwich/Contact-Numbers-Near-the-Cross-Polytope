/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Data.T5
import ContactProofs.Search.Data.T6

namespace ContactProofs.Search

nodes D6_7_0 "5 18 10 58 2 0 e0 60 20 70 2 0 e1 60 40 70 2 0 e1 14 4 54 2 0 e0 14 10 34 2 0 e0 2 ff 0 443214c7
fd 1 443214c7 0 1 51 11 51 0 3 1880 0 0 1 43 3 43 0 3 1820 0 0 0 0 0 0 0 0 6 60 40 62 2 0 e0 50 40
52 2 0 e0 c 4 2c 2 0 e1 6 4 98 2 0 41 50 10 58 2 0 e0 c 8 4c 2 0 e1 1 ff 2 443214c7 0 1 49 9 49 0
3 1860 1 ff 3 443214c7 0 1 49 9 49 0 3 1860 1 ff 4 443214c7 0 0 0 0 3 60 20 68 2 0 e4 60 0 61 1 2
18a4 60 40 62 2 0 e4 2 ff 5 443214c7 ef 6 443214c7 0 1 51 11 51 0 3 1880 1 ff 7 443214c7 0 4 30 10
c8 2 0 85 30 20 c2 2 0 a4 50 40 a4 2 0 c4 60 20 68 2 0 e4 2 8f 8 443214c7 ff 9 443214c7 0 0 1 ff a
443214c7 0 0 0 0"

noncomputable def B6_7_0 : Bool :=
  runLow (nat_lit 6) (nat_lit 7) (nat_lit 4) (nat_lit 46) (nat_lit 11) T6_8 T5_7 D6_7_0 (nat_lit 0)
checked C6_7_0 : B6_7_0

end ContactProofs.Search
