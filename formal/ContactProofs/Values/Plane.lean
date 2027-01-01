/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Values.Near
import ContactProofs.Values.Checker

namespace ContactProofs.Values

/-- NEAR, Theorem A, the five planar lattice sites. -/
theorem stripPlane_proof : Values.stripPlane := by
  refine ⟨Cert.triangular, ?_⟩
  rintro m ⟨X,hX,hs,rfl⟩
  have h := nearClique_proof 2 5 (by decide) (by decide) X hX hs
  norm_num [Nat.choose] at h
  omega

end ContactProofs.Values
