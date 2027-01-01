/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.SixTrace
import ContactProofs.PaperA.SixMetric

/-! # The width-two row in dimension six -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

theorem six_two_impossible {X : Finset (E 6)} (F : FinalStage X) (hw : F.w = 2)
    (he : noncontacts F.Q.B = F.Q.B.card+6) : False := by
  obtain ⟨L,hn,hs,hd,p,n,H⟩ := F.six_segment hw he
  exact H.twelve_impossible hn hs hd

#print axioms six_two_impossible

end ContactProofs.PaperA
