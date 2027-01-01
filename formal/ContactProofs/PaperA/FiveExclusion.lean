/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FiveExpansion

/-! # Excluding five outsiders at minimum width -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

open scoped RealInnerProductSpace
variable {d : ℕ} {X : Finset (E d)} {F : FinalStage X} {x y : E d}

theorem five_outsiders_impossible (G : FinalStage X) (hw : G.w+6 = d) : False := by
  let P : ∀ C : G.Cs, FivePlane G C := fun C => Classical.choice (FivePlane.make hw C)
  obtain ⟨a,ha,b,hb,hab,hd⟩ := FinalStage.five_different hw
  have ht := (G.five_structure hw).1 a ha b hb hab
  have hh := ray_gt_three (G.pos (G.po_sub ha)) (G.pos (G.po_sub hb))
    (FinalStage.five_length P hw ha) (FinalStage.five_length P hw hb) ht
  rw [FinalStage.five_dot P hw ha hb] at hh
  have hz : (∑ C, ⟪(P C).proj a,ray G.c b⟫) ≤ 0 :=
    sum_nonpos fun C _ => ((P C).different hw ha hb (hd _ C.property)).le
  have hu : (G.w : ℝ) ≤ 1 := by
    have h : G.w ≤ 1 := by have := G.dim; omega
    exact_mod_cast h
  linarith only [hh,hz,hu]

#print axioms five_outsiders_impossible

end ContactProofs.PaperA
