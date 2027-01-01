/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Scaled

/-! # The exterior coordinates and the repeated sign equation in Theorem `th:contain` -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {x y z c : E d}

/-- Height t in the paper's coordinates after multiplying lengths by sqrt(2). -/
def excess (c x : E d) := dist x c ^ 2 - 1/2

/-- The vector v in z = tv in the last two subcases. -/
def ray (c x : E d) := (Real.sqrt 2 / excess c x) • (x - c)

theorem ray_scale (hx : 0 < excess c x) :
    excess c x • ray c x = Real.sqrt 2 • (x - c) := by
  rw [ray, smul_smul, mul_div_cancel₀ _ hx.ne']

theorem ray_length (hx : 0 < excess c x) :
    ‖ray c x‖ ^ 2 * excess c x ^ 2 = 1 + 2 * excess c x := by
  have he := congrArg (fun v : E d => ‖v‖ ^ 2) (ray_scale hx)
  rw [norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, Real.sq_sqrt (by norm_num), ← dist_eq_norm] at he
  rw [mul_comm, he, excess]
  ring

/-- Both parts of equation `eq:outside` after dividing by positive t. -/
theorem ray_contact (hx : 0 < excess c x) (hz : dist z c ^ 2 = 1/2) :
    (1 ≤ dist x z ↔ ⟪ray c x, Real.sqrt 2 • (z - c)⟫ ≤ 1) ∧
    (dist x z = 1 ↔ ⟪ray c x, Real.sqrt 2 • (z - c)⟫ = 1) := by
  have hi : excess c x * ⟪ray c x, Real.sqrt 2 • (z - c)⟫ =
      1 + excess c x - dist x z ^ 2 := by
    rw [← real_inner_smul_left, ray_scale hx, real_inner_smul_left, real_inner_smul_right,
      ← mul_assoc, ← sq, Real.sq_sqrt (by norm_num)]
    have he := norm_sub_sq_real (x - c) (z - c)
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, hz] at he
    unfold excess
    linarith
  rw [sep_sq, contact_sq]
  constructor
  · constructor <;> intro h <;> nlinarith only [hx,h,hi]
  · constructor
    · intro h
      apply mul_left_cancel₀ hx.ne'
      rw [hi, mul_one, h]
      ring
    · intro h
      rw [h,mul_one] at hi
      linarith

/-- Touching exterior points have positive inner product, also after
division by their two possibly different heights. -/
theorem ray_positive (hx : 0 < excess c x) (hy : 0 < excess c y)
    (h : dist x y = 1) : 0 < ⟪ray c x, ray c y⟫ := by
  have he := norm_sub_sq_real (x - c) (y - c)
  rw [sub_sub_sub_cancel_right, ← dist_eq_norm, h, ← dist_eq_norm, ← dist_eq_norm] at he
  have hi : 0 < ⟪x - c,y - c⟫ := by
    unfold excess at hx hy
    linarith
  rw [ray, ray, real_inner_smul_left, real_inner_smul_right]
  positivity

theorem same_excess (hx : 0 < excess c x) (hy : 0 < excess c y)
    (hl : ‖ray c x‖^2 = ‖ray c y‖^2) : excess c x = excess c y := by
  have he := ray_length hy
  rw [← hl] at he
  have hh : (‖ray c x‖^2 * excess c x * excess c y + 1) *
      (excess c x - excess c y) = 0 := by
    linear_combination excess c y * ray_length hx - excess c x * he
  have hp : 0 < ‖ray c x‖^2 * excess c x * excess c y + 1 := by positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hp.ne')

/-- Equation `eq:repeat`. Reversing h unit signs has squared cost 4h. -/
theorem repeated_signs (hx : 0 < excess c x) (hy : 0 < excess c y)
    (hl : ‖ray c x‖^2 = ‖ray c y‖^2) (ht : dist x y = 1)
    {h : ℕ} (hs : ‖ray c x - ray c y‖^2 = 4 * (h : ℝ)) :
    4 * (h : ℝ) * excess c x ^ 2 = 2 ∧
      ‖ray c x‖^2 = 2 * (h : ℝ) + 2 * Real.sqrt (2 * (h : ℝ)) := by
  have he := same_excess hx hy hl
  have hv : excess c x • (ray c x - ray c y) = Real.sqrt 2 • (x - y) := by
    rw [smul_sub, ray_scale hx, he, ray_scale hy, ← smul_sub, sub_sub_sub_cancel_right]
  have hh := congrArg (fun v : E d => ‖v‖ ^ 2) hv
  rw [norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, Real.sq_sqrt (by norm_num), hs, ← dist_eq_norm, ht] at hh
  have h₁ : 4 * (h : ℝ) * excess c x ^ 2 = 2 := by linarith
  have h₂ : Real.sqrt (2 * (h : ℝ)) * excess c x = 1 := by
    have hp : 0 ≤ Real.sqrt (2 * (h : ℝ)) * excess c x := by positivity
    have hsq : (Real.sqrt (2 * (h : ℝ)) * excess c x)^2 = 1 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith
    nlinarith
  refine ⟨h₁, mul_right_cancel₀ (pow_ne_zero 2 hx.ne') ?_⟩
  rw [ray_length hx]
  linear_combination -h₁ / 2 - 2 * excess c x * h₂

/-- In the path case a repeated choice with L ≥ 5 must reverse both
free signs. The height is one half and the squared length is eight. -/
theorem repeated_two (hx : 0 < excess c x) (hy : 0 < excess c y)
    (hl : ‖ray c x‖^2 = ‖ray c y‖^2) (ht : dist x y = 1)
    {h : ℕ} (hs : ‖ray c x - ray c y‖^2 = 4 * (h : ℝ))
    (hh : h ≤ 2) (hb : 5 ≤ ‖ray c x‖^2) :
    h = 2 ∧ excess c x = 1/2 ∧ ‖ray c x‖^2 = 8 := by
  obtain ⟨ha,he⟩ := repeated_signs hx hy hl ht hs
  have h2 : h = 2 := by
    by_contra hn
    have hk : (h : ℝ) ≤ 1 := by exact_mod_cast (show h ≤ 1 by omega)
    have hr : Real.sqrt (2 * (h : ℝ)) < 3/2 := by
      nlinarith [Real.sq_sqrt (show 0 ≤ 2 * (h : ℝ) by positivity)]
    linarith
  subst h
  norm_num at ha
  have hx' : excess c x = 1/2 := by nlinarith
  have hr := ray_length hx
  rw [hx'] at hr
  exact ⟨rfl,hx',by linarith⟩

#print axioms repeated_two
#print axioms ray_contact
#print axioms ray_positive
#print axioms repeated_signs
end ContactProofs.PaperA
