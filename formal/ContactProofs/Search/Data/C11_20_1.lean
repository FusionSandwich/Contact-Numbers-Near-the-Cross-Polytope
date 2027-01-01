/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Data.T10
import ContactProofs.Search.Data.T11

namespace ContactProofs.Search

nodes D11_20_1 "0 0 3 3be53 0 a0823398854254b8b99283db3 3c234 0 a0824414663a92b83d938b9b2 3ba74 1
d04538cc82254d5b24f9ba30 7 c9c 4 14c1ee a 0 c12804b39143 b64 4 48bfc a 0 c728a9020c20 846a 2
1a19e6 a 0 e22002f31543 43509 1 47d1d a 0 1b2718147ace1 8392 2 5d3b2 a 0 e6206851804d 42e2 2 453fa
a 0 c82868c20c02 2474 4 1965a6 a 0 e11804d31544 1 100607 0 9503308874ae0c53dae8ca74 3 3b9f2 1
8a8428ce83254d7457063e72 3b633 1 8a85190c74254c849af5ba33 3b214 1 8a83215063a54b7cd8e6c251 4 93ed1
1 93ed1 a 0 e55104100d34 6bb38 8 6bb38 a 0 e55106200534 fffff 20f 102b5f 9 2 5127331055bc8a 13c70
10 53e78 a 0 e550c82a2420 0 0"

noncomputable def B11_20_1 : Bool :=
  runNodes (nat_lit 11) (nat_lit 48) (nat_lit 20) (nat_lit 1) (nat_lit 2) T11_21 T10_21 T10_20 D11_20_1 (nat_lit 1)
set_option maxRecDepth 20000 in
checked C11_20_1 : B11_20_1

end ContactProofs.Search
