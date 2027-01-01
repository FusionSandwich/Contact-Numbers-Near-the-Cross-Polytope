/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.QuadCode
import ContactProofs.PaperA.QuadFrame

/-! # The contribution of the three pair signs -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA.QuadFrame

open scoped RealInnerProductSpace
variable {d : ℕ} {Z O : Finset (E d)} {c x y : E d}
variable (F : QuadFrame Z)
open TripleSign
variable (H : QuadData Z O c)
include H

/-- Subtract the three free sign contributions from the first ray. -/
theorem product (hx : x ∈ O) (hy : y ∈ O) :
    ⟪ray c x,ray c y⟫ = ⟪F.residual c x,ray c y⟫ +
      (3 - 2*(flips (F.word c x) (F.word c y) : ℝ)) := by
  obtain ⟨hi,hj,hk⟩ := F.coords H hy
  rw [residual,inner_sub_left,sumSigns,inner_add_left,inner_add_left,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_comm (ray c y) (radial c F.i),real_inner_comm (ray c y) (radial c F.j),
    real_inner_comm (ray c y) (radial c F.k),← hi,← hj,← hk,sign_inner]
  ring

theorem residual_dot (hx : x ∈ O) (y : E d) :
    ⟪F.residual c x,F.residual c y⟫ = ⟪F.residual c x,ray c y⟫ := by
  obtain ⟨hi,hj,hk⟩ := F.normal H hx
  change ⟪F.residual c x,ray c y - F.sumSigns c (F.word c y)⟫ = _
  simp only [sumSigns,inner_sub_right,inner_add_right,real_inner_smul_right,
    hi,hj,hk,mul_zero,add_zero,sub_zero]

theorem count_outside : 5 ≤ O.card := by
  have := H.dim
  rw [H.outside]
  omega

/-- If the residual vector is fixed, the last sign may be taken constant. -/
theorem varies (h : ∀ x ∈ O, ∀ y ∈ O, F.residual c x = F.residual c y) : False := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < O.card from lt_of_lt_of_le (by decide) (count_outside H))
  refine not_four_words (count_outside H) H.touch H.pos (fun x => (F.word c x,true))
    (‖F.residual c a‖^2+3) ?_
  intro x hx y hy
  rw [F.product H hx hy,← F.residual_dot H hx y,h x hx a ha,h y hy a ha,
    real_inner_self_eq_norm_sq]
  simp only [fourFlips,if_true,add_zero]
  ring

#print axioms product
#print axioms varies

end ContactProofs.PaperA.QuadFrame
