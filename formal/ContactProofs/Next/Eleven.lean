/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Next.Leaf
import ContactProofs.Next.Nine
import ContactProofs.Next.Terminal

/-! # Eleven points in dimension four -/

namespace ContactProofs.Values

/-- Eleven §§1–5, using only the ten-point upper bound from Endpoints §4.
The lower bound is the exact certificate checked with the release values. -/
theorem eleven_proof (ten : Next.TenUpper) : Values.eleven := by
  refine ⟨Next.lower_eleven,?_⟩
  rintro e ⟨X,hn,hs,rfl⟩
  by_contra! he
  have bad := Next.bad_of_large ten hs hn he
  have h9 := bad.nine
  exact bad.contradiction h9 (bad.no_seven h9)

#print axioms eleven_proof
end ContactProofs.Values
