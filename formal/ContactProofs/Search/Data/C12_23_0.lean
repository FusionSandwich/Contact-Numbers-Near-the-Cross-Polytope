/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Data.T11
import ContactProofs.Search.Data.T12

namespace ContactProofs.Search

nodes D12_23_0 "8 1a8701 1 3ad729 c 0 498a4942e7609a1 4040d5 1 b88bb9 c 0 1a928081c731056 500ad 1 b24ef1 c 0
498880820728872 5a2b22 2 7aab23 c 0 24d420b5ecb81c7 57001d 1 571c3d c 0 b290501df760569 3e3c42 2
3f3c62 c 0 b206a62ded75e00 1040b9 1 d893c7 c 0 12928081c729074 763802 2 76b952 c 0 99945635777ba00
0 2 3cab6 0 6e249c65511068d2ac5b5cf84e56 3ce97 0 6e25188548d0794ecc5b5ee85235"

noncomputable def B12_23_0 : Bool :=
  runNodes (nat_lit 12) (nat_lit 53) (nat_lit 23) (nat_lit 0) (nat_lit 1) (.leaf (nat_lit 0)) T11_24 T11_23 D12_23_0 (nat_lit 0)
set_option maxRecDepth 20000 in
checked C12_23_0 : B12_23_0

end ContactProofs.Search
