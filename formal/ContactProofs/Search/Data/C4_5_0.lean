/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Data.T3
import ContactProofs.Search.Data.T4

namespace ContactProofs.Search

nodes D4_5_0 "0 0 0 2 6 2 e 2 0 a0 6 4 16 2 0 a0 4 3e 0 111464 37 1 308885 3f 2 110c85 2f 1 408865 0 1 15 5 15 0
3 1040 1 3f 3 110c85 0 0 1 3f 4 110c85 0 3 6 4 e 2 0 a0 3 2 34 2 0 20 6 2 16 2 0 a0 4 3f 5 110c85
37 6 110c85 27 7 110c85 2f 6 111065 0 0 1 3f 8 110c85 0 0 2 2f 9 110c85 3f a 110c85 0 0 1 3f b
110c85 0 0 2 2f 0 110c85 3f c 110c85 0"

noncomputable def B4_5_0 : Bool :=
  runLow (nat_lit 4) (nat_lit 5) (nat_lit 2) (nat_lit 28) (nat_lit 13) T4_6 T3_5 D4_5_0 (nat_lit 0)
checked C4_5_0 : B4_5_0

end ContactProofs.Search
