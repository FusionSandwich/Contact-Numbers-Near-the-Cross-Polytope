/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FinalStage

/-! # Four alternatives at the last levels in dimensions six and seven -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {X : Finset (E d)}

theorem prune_low {w : ℕ} (hd : d = 6 ∨ d = 7) (hw : w+6 = d) :
    pruningBound d w 5 = 7 := by
  rcases hd with rfl|rfl
  · rw [show w = 0 by omega]; decide
  · rw [show w = 1 by omega]; decide

namespace FinalStage
variable (F : FinalStage X)

abbrev Z := sphereSlice X F.c

theorem level_three : TreeStage F.Z F.R.S F.R.U F.R.D F.c ∧ (F.R.S \ F.Z).card = 3 :=
  F.R.stage (by decide) (F.sub.trans F.rt.subset) F.section_size F.count

theorem level_four : TreeStage F.Z F.Q.S F.Q.U F.Q.D F.c ∧ (F.Q.S \ F.Z).card = 4 :=
  F.Q.stage (by decide) (F.sub.trans (F.rt.subset.trans F.qr.subset)) F.section_size F.count

theorem level_five : TreeStage F.Z F.P.S F.P.U F.P.D F.c ∧ (F.P.S \ F.Z).card = 5 :=
  F.P.stage (by decide) (F.sub.trans (F.rt.subset.trans (F.qr.subset.trans F.pq.subset)))
    F.section_size F.count

theorem low_width (hw : F.w+6 = d) : noncontacts F.P.B = F.P.B.card+7 := by
  have he := F.P.edges
  change noncontacts F.P.B ≤ F.P.B.card + pruningBound d F.w 5 at he
  rw [prune_low F.dim hw] at he
  have hl := F.P.lower F.deep (by decide)
  omega

theorem alternatives :
    (F.w+6 = d ∧ noncontacts F.P.B = F.P.B.card+7) ∨
    (d ≤ F.w+5 ∧ noncontacts F.Q.B = F.Q.B.card+5) ∨
    (d = 6 ∧ F.w = 2 ∧ noncontacts F.Q.B = F.Q.B.card+6) ∨
    (F.w+3 = d ∧ noncontacts F.Q.B = F.Q.B.card+6) := by
  have hd := F.dim
  have hw := (F.R.three_level F.deep).2
  by_cases h : F.w+6 = d
  · exact Or.inl ⟨h,F.low_width h⟩
  have hh := F.Q.four_level F.deep hd
  omega

end FinalStage
#print axioms FinalStage.level_three
#print axioms FinalStage.alternatives

end ContactProofs.PaperA
