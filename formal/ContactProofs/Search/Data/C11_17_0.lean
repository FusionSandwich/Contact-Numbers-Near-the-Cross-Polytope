/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Data.T10
import ContactProofs.Search.Data.T11

namespace ContactProofs.Search

nodes D11_17_0 "0 0 6 3adaf 1 220088a4198ea6392d42e0f 3a9cf 1 220088a3218e96b94c42df0 3ad90 1
22008885198ea5bd0d4b20e 3a5d0 1 22008883298e86bd4b4b1d0 3a991 1 22008865218e95c10c535ee 3a5b1 1
22008864298e86412b535cf 0 0 3 399d1 2 11094432214b31d2d639f0 395f1 2 110904329d2b3214e635f0 39211
2 1108c442992a3a16f635d0 0 0 0 0 0 0 0 0 0 0 0 0"

noncomputable def B11_17_0 : Bool :=
  runNodes (nat_lit 11) (nat_lit 48) (nat_lit 17) (nat_lit 0) (nat_lit 3) (.leaf (nat_lit 0)) T10_18 T10_17 D11_17_0 (nat_lit 0)
set_option maxRecDepth 20000 in
checked C11_17_0 : B11_17_0

end ContactProofs.Search
