/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Data.T10
import ContactProofs.Search.Data.T11

namespace ContactProofs.Search

nodes D11_19_0 "0 0 4 3b612 1 4c23298e22212c52e2f73612 3ba32 1 cc02298e32212d53a305b1f2 3be13 1
cc03218e22a12e5364f62e11 3b233 1 4c22218e32a12b532506b9f1 0 0 4 3b5d1 1 663310e22a12c6c14b7ba51
3b212 1 664288c33a12b7c58a73612 3adf3 1 66238ca43212a7496c6be30 3c653 2 662190e5321318494b639af 0
0 1 3a253 3 45319c853456c4352a939f0"

noncomputable def B11_19_0 : Bool :=
  runNodes (nat_lit 11) (nat_lit 48) (nat_lit 19) (nat_lit 0) (nat_lit 4) (.leaf (nat_lit 0)) T10_20 T10_19 D11_19_0 (nat_lit 0)
set_option maxRecDepth 20000 in
checked C11_19_0 : B11_19_0

end ContactProofs.Search
