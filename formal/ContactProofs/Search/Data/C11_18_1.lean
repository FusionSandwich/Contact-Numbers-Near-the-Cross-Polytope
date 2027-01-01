/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Data.T10
import ContactProofs.Search.Data.T11

namespace ContactProofs.Search

nodes D11_18_1 "0 0 5 3b1ae 0 242198a121d0b6352a73e30 3adf1 0 2411988229d0a7412b645ed 3b611 1
241188c429d0f641495b9b1 3b9f2 1 24110ca431d0e6c52a5bd90 3aa12 0 2411148331d097c54b6c1cc 0 0 2
39e12 2 32118642a5676214f6ba30 39a32 2 321146432147625706ba2f"

noncomputable def B11_18_1 : Bool :=
  runNodes (nat_lit 11) (nat_lit 48) (nat_lit 18) (nat_lit 0) (nat_lit 3) (.leaf (nat_lit 0)) T10_19 T10_18 D11_18_1 (nat_lit 1)
set_option maxRecDepth 20000 in
checked C11_18_1 : B11_18_1

end ContactProofs.Search
