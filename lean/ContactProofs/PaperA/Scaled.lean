/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Definitions

/-! # Scaled coordinates for the constructions of Paper A -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ}

/-- Convert the paper's coordinates in units of `1/√2` to the shared metric. -/
def site (v : Fin d → ℝ) : E d := WithLp.toLp 2 fun i => v i / Real.sqrt 2

@[simp] theorem site_apply (v : Fin d → ℝ) (i : Fin d) :
    site v i = v i / Real.sqrt 2 := rfl

theorem site_surjective (x : E d) : ∃ v, site v = x := by
  refine ⟨fun i => x i * Real.sqrt 2, ?_⟩
  ext i
  rw [site_apply, mul_div_cancel_right₀ _ (by positivity)]

theorem sep_sq (x y : E d) : 1 ≤ dist x y ↔ 1 ≤ dist x y ^ 2 := by
  have hn := dist_nonneg (x := x) (y := y)
  constructor <;> intro h <;> nlinarith

theorem contact_sq (x y : E d) : dist x y = 1 ↔ dist x y ^ 2 = 1 := by
  have hn := dist_nonneg (x := x) (y := y)
  constructor <;> intro h <;> nlinarith

theorem site_dist_sq (v w : Fin d → ℝ) :
    dist (site v) (site w) ^ 2 = (∑ i, (v i - w i) ^ 2) / 2 := by
  rw [EuclideanSpace.dist_sq_eq, sum_div]
  apply sum_congr rfl
  intro i _
  rw [Real.dist_eq, sq_abs, site_apply, site_apply, ← sub_div, div_pow,
    Real.sq_sqrt (by norm_num)]

theorem site_norm_sq (v : Fin d → ℝ) : ‖site v‖ ^ 2 = (∑ i, v i ^ 2) / 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, sum_div]
  apply sum_congr rfl
  intro i _
  rw [site_apply, div_pow, Real.sq_sqrt (by norm_num)]

/-- Polarization in scaled coordinates. -/
theorem site_distance (v w : Fin d → ℝ) :
    dist (site v) (site w) ^ 2 =
      ((∑ i, v i ^ 2) + (∑ i, w i ^ 2) - 2 * ∑ i, v i * w i) / 2 := by
  rw [site_dist_sq, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

theorem axis_apply (i j : Fin d) :
    axis i j = if j = i then 1 / Real.sqrt 2 else 0 := by
  rw [axis, EuclideanSpace.single, PiLp.single_apply]

theorem axis_norm (i : Fin d) : ‖axis i‖ ^ 2 = 1 / 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, sum_eq_single_of_mem i (mem_univ _)]
  · rw [axis_apply, ite_eq_left rfl, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  · intro j _ hj
    simp [axis_apply, hj]

theorem axis_inner (x : E d) (i : Fin d) :
    ⟪x, axis i⟫ = (1 / Real.sqrt 2) * x i := by
  simp [axis, EuclideanSpace.inner_single_right]

/-- The two squared distances on axis `i` in equation `eq:cap`. -/
theorem site_axis (v : Fin d → ℝ) (i : Fin d) :
    dist (site v) (axis i) ^ 2 = ((∑ j, v j ^ 2) + 1) / 2 - v i ∧
    dist (site v) (-axis i) ^ 2 = ((∑ j, v j ^ 2) + 1) / 2 + v i := by
  have h : ⟪site v, axis i⟫ = v i / 2 := by
    rw [axis_inner, site_apply, div_mul_div_comm, one_mul, ← sq, Real.sq_sqrt (by norm_num)]
  constructor
  · rw [dist_eq_norm, norm_sub_sq_real, site_norm_sq, axis_norm, h]
    ring
  · rw [dist_eq_norm, norm_sub_sq_real, norm_neg, inner_neg_right, site_norm_sq, axis_norm, h]
    ring

#print axioms site_axis

end ContactProofs.PaperA
