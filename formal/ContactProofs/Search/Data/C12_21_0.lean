/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Data.T11
import ContactProofs.Search.Data.T12

namespace ContactProofs.Search

nodes D12_21_0 "b ba312 2 2e10eb a 0 417c1338a1a4 1c520e 4 2aad54 a 0 1029a69273061 1cd612 0 2c17c6 a 0
f572933a05e4 171144 100 1f1546 a 0 20f1c4a8aba64 1fca80 0 34ab0e a 0 b256117cdc7 18fa21 0 235b8c a
0 754bdb371680 1fc904 0 39c259 a 0 29abe0b8a242 2fe18 0 22bb98 a 0 a431c020d54e 40561 20 2238be a
0 83104b252006 e9e06 0 22b2e3 a 0 c7ac99352c41 13e0 80 817fa a 0 c519eb020820 0 4 3c232 0
2a03a022190a67c22952d8d74a74 3b1b3 0 2a0114663a0245b24e7a5aa85233 3adf4 0
2a0190253a04653a6d7ad8984a34 3a9d5 0 2a0098443a0654b68c7a9cb84e32"

noncomputable def B12_21_0 : Bool :=
  runNodes (nat_lit 12) (nat_lit 53) (nat_lit 21) (nat_lit 0) (nat_lit 1) (.leaf (nat_lit 0)) T11_22 T11_21 D12_21_0 (nat_lit 0)
set_option maxRecDepth 20000 in
checked C12_21_0 : B12_21_0

end ContactProofs.Search
