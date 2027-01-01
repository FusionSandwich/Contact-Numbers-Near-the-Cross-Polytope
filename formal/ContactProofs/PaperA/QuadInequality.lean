/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Outside
import ContactProofs.PaperA.PathArithmetic
import ContactProofs.PaperA.ThreeSigns

/-! # The inner product test for changing the missed path vertex -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

open scoped RealInnerProductSpace
variable {d : ℕ} {Z O : Finset (E d)} {c x y : E d}

theorem ray_short (hx : 0 < excess c x) (hl : 6 ≤ ‖ray c x‖^2) :
    excess c x < 2/3 := by
  have h := mul_le_mul_of_nonneg_right hl (sq_nonneg (excess c x))
  rw [ray_length hx] at h
  nlinarith

/-- A quantitative form of positivity for touching rays. -/
theorem ray_gt_three (hx : 0 < excess c x) (hy : 0 < excess c y)
    (hx' : 6 ≤ ‖ray c x‖^2) (hy' : 6 ≤ ‖ray c y‖^2) (ht : dist x y = 1) :
    3 < ⟪ray c x,ray c y⟫ := by
  have h := norm_sub_sq_real (x-c) (y-c)
  rw [sub_sub_sub_cancel_right,← dist_eq_norm,ht,← dist_eq_norm,← dist_eq_norm] at h
  have he : excess c x * excess c y * ⟪ray c x,ray c y⟫ = excess c x + excess c y := by
    rw [mul_assoc,← real_inner_smul_right,← real_inner_smul_left,
      ray_scale hx,ray_scale hy,real_inner_smul_left,real_inner_smul_right,← mul_assoc,
      ← sq,Real.sq_sqrt (by norm_num)]
    unfold excess
    linarith
  apply lt_of_mul_lt_mul_left _ (mul_pos hx hy).le
  rw [he]
  linarith only [mul_lt_mul_of_pos_right (ray_short hx hx') hy,
    mul_lt_mul_of_pos_right (ray_short hy hy') hx]

theorem flips_eq_zero : ∀ s t : TripleSign, TripleSign.flips s t = 0 → s = t := by
  decide +kernel

/-- Different members of the three allowed positions in the path
plane have negative inner product. -/
theorem path_dot_neg {l r l' r' a b : ℝ} (ha : a < -1) (hb : b < -1)
    (h : (l = 1 ∧ r = 1) ∨ (l = a ∧ r = 1) ∨ (l = 1 ∧ r = b))
    (h' : (l' = 1 ∧ r' = 1) ∨ (l' = a ∧ r' = 1) ∨ (l' = 1 ∧ r' = b))
    (hne : (l,r) ≠ (l',r')) : l*l'+r*r' < 0 := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases h' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    first | exact (hne rfl).elim | linarith

#print axioms ray_gt_three
#print axioms path_dot_neg

end ContactProofs.PaperA
