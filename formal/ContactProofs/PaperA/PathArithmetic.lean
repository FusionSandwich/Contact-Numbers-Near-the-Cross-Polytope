/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Statements

/-! # The exceptional coordinate magnitudes in the path case -/

namespace ContactProofs.PaperA

/-- A nontrivial path choice has absolute coordinate greater than one. -/
theorem path_ratio {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (he : u^2 + v^2 = 1) : -(1+v)/u < -1 := by
  rw [div_lt_iff₀ hu]
  nlinarith

/-- If this choice repeats, its squared coordinate is 9−d. Eliminating
the other path coefficient gives the formula in the paper. -/
theorem path_value {d : ℕ} {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (he : u^2 + v^2 = 1) (hr : (d : ℝ) - 1 + (-(1+v)/u)^2 = 8) :
    (10 - (d : ℝ)) * v = 8 - d := by
  have hh : ((-(1+v)/u)^2) * (1-v) = 1+v := by
    rw [div_pow,div_mul_eq_mul_div,div_eq_iff (pow_ne_zero 2 hu.ne')]
    linear_combination -(1+v) * he
  linear_combination (1-v) * hr - hh

theorem incompatible_repeats {d : ℕ} {u v : ℝ} (hd : d = 5 ∨ d = 6)
    (hu : 0 < u) (hv : 0 < v) (he : u^2 + v^2 = 1)
    (ha : (d : ℝ) - 1 + (-(1+v)/u)^2 = 8)
    (hb : (d : ℝ) - 1 + (-(1+u)/v)^2 = 8) : False := by
  have hx := path_value hu hv he ha
  have hy := path_value hv hu (by linarith) hb
  rcases hd with rfl|rfl <;> norm_num at hx hy
  · have hu' : u = 3/5 := by linarith
    have hv' : v = 3/5 := by linarith
    rw [hu',hv'] at he
    norm_num at he
  · have hu' : u = 1/2 := by linarith
    have hv' : v = 1/2 := by linarith
    rw [hu',hv'] at he
    norm_num at he

/-- Two reversed signs account for the entire squared difference. -/
theorem two_sign_cost {a b c e : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) (he : e = 1 ∨ e = -1) :
    ∃ h : ℕ, h ≤ 2 ∧ 4 - 2*(a*c + b*e) = 4*(h : ℝ) ∧
      (h = 2 → c = -a ∧ e = -b ∧ a ≠ c) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases hc with rfl|rfl <;> rcases he with rfl|rfl <;>
    first | (refine ⟨0,?_⟩; norm_num <;> done)
          | (refine ⟨1,?_⟩; norm_num <;> done)
          | (refine ⟨2,?_⟩; norm_num <;> done)

#print axioms incompatible_repeats
#print axioms two_sign_cost
end ContactProofs.PaperA
