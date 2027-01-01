/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Data.S2

namespace ContactProofs.Search

nodes K2_0 "0 1 4 0 22 0"

noncomputable def F2_0 : Bool :=
  run₄ (nat_lit 2) (nat_lit 2) (nat_lit 0) (nat_lit 1) S3 S2 K2_0 (nat_lit 0)

set_option maxRecDepth 20000 in
checked H2_0 : F2_0

end ContactProofs.Search
