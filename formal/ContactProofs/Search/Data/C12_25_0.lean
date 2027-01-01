/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Data.T11
import ContactProofs.Search.Data.T12

namespace ContactProofs.Search

nodes D12_25_0 "15 17fdc08 408 2efc91a e 0 1218df2054b169c194 7f80 4000 20e91ff e 0 9028c4171d4942dac 1f7e642
800002 387d257 e 0 cb1bee0c8655a594d 1801ad0 200 347272f e 0 20f428034ad9821cd7 158c220 20 2b738d5
e 0 18d8dea12d3167ba69 31b60 10000 12b5f69 e 0 1ac759e6c808309d52 1ff6078 80008 3af7251 e 0
d3a8121c8dd16d0b6 515d0 40 973dd3 e 0 26e119f7c840b19629 1816e0 80 58b6ef e 0 386da47c8c0b122a4
c00de0 100 d80ffe e 0 ea59a08c88291b304 1ffdc08 1000008 3f3d906 e 0 cb21ee0c8dee94eca 366880 40000
37798f e 0 2311152cc0d37e2c0 60eb0 800 2ab395b e 0 275a08015924a3a625 1801ad0 1000 1b0bad7 e 0
2f1638f4c84a3122ca 35b010 8000 1f5b516 e 0 1740924fccec0bba29 168a410 2000 3d3c98e e 0
29720606d5e4c5a6a 158c220 400000 2e5be0e e 0 107036a1b4e857bb09 ee0c00 20000 317d24f e 0
a7427008ceabbcaca 1fbe494 100004 3b5d1b2 e 0 6fc040cc8a168b66a 1b0c090 200000 1f9e8d2 e 0
11403035ccd4db4222 bc70 10 bfff e 0 251818a4cb92838820 1 200000f 0 13248712d832a14d94dd0ac5f4b5f19
0"

noncomputable def B12_25_0 : Bool :=
  runNodes (nat_lit 12) (nat_lit 53) (nat_lit 25) (nat_lit 1) (nat_lit 0) T12_26 (.leaf (nat_lit 0)) T11_25 D12_25_0 (nat_lit 0)
set_option maxRecDepth 20000 in
checked C12_25_0 : B12_25_0

end ContactProofs.Search
