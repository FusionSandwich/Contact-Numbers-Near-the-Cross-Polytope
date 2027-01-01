/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Data.T4
import ContactProofs.Search.Data.T5

namespace ContactProofs.Search

nodes D5_6_0 "3 6 4 26 2 0 c0 a 2 1a 2 0 c0 c 8 1c 2 0 c0 3 5f 0 a110c86 7f 1 22190a6 6f 0 8110ca6 0 4 c 8 e 2 0
c0 30 10 31 2 0 c1 c 4 2c 2 0 c0 30 20 34 2 0 c1 3 7e 0 2219885 7f 2 22190a6 7d 0 40429843 0 1 29
9 29 0 3 1460 1 7f 3 22190a6 0 0 0 0 0 0 0 1 29 9 29 0 3 1460 1 7f 4 22190a6 0 6 30 20 32 2 0 c3
30 0 31 1 2 1483 3 2 64 2 0 20 30 10 34 2 0 c3 6 2 e 2 0 c0 6 4 16 2 0 c0 2 77 5 c01110a6 7f 6
22190a6 0 7 18 8 64 2 0 64 18 10 64 2 0 83 5 4 52 2 0 40 6 2 26 2 0 c0 30 10 34 2 0 c3 3 1 64 2 0
1 28 20 54 2 0 a3 1 7f 7 22190a6 0 0 1 7f 8 22190a6 0 0 4 5f 9 2219486 7f a 22190a6 6f 9 22190a6
4f b 22190a6 0 0 1 7f c 22190a6 0 0 0 0 0 1 7f d 22190a6 0"

noncomputable def B5_6_0 : Bool :=
  runLow (nat_lit 5) (nat_lit 6) (nat_lit 3) (nat_lit 36) (nat_lit 14) T5_7 T4_6 D5_6_0 (nat_lit 0)
checked C5_6_0 : B5_6_0

end ContactProofs.Search
