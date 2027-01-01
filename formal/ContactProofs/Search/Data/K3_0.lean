/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Data.S2

namespace ContactProofs.Search

nodes K3_0 "0 1 8 0 443 0"

noncomputable def F3_0 : Bool :=
  run₄ (nat_lit 2) (nat_lit 3) (nat_lit 0) (nat_lit 1) S4 S3 K3_0 (nat_lit 0)

set_option maxRecDepth 20000 in
checked H3_0 : F3_0

end ContactProofs.Search
