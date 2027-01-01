/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.ExceptionalCore

/-! # The ambient exceptional congruence class -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

/-- The ambient isometry in the exception has dimension five. -/
def ExceptionalCopy {d : ℕ} (X : Finset (E d)) : Prop :=
  ∃ h : d = 5, Congruent exceptional (h ▸ X : Finset (E 5))

end ContactProofs.PaperA
