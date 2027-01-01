/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.QuadPath
import ContactProofs.PaperA.QuadPairs

/-! # Excluding the interior endpoint with one extra edge -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {Z O : Finset (E d)} {c x y : E d}

/-- The cases of an extra light edge and an extra critical edge
in Section three_small. -/
theorem no_quad (H : QuadData Z O c) : False := by
  obtain ⟨F⟩ := QuadFrame.make H
  rcases F.size H with h|h
  · exact F.no_pairs H h
  · obtain ⟨G⟩ := QuadPlane.make F H h
    exact G.impossible H

#print axioms no_quad

end ContactProofs.PaperA
