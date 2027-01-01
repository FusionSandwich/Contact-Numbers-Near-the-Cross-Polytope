/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.SignConstruction
import ContactProofs.PaperA.WordPadding

/-! # Pairwise touching sign words -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

/-- The sign words have precisely 2k disagreements for each pair. -/
theorem many_signs : ManySigns := by
  intro j k hk d T ht
  exact pad_signs (sign_order (j+1) k hk) T ht

#print axioms many_signs

end ContactProofs.PaperA
