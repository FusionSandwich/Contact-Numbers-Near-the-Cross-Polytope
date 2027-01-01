/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.SquareRows
import ContactProofs.PaperA.SharpField

/-! # The local square-root constant of the odd-square example: lower bound -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA.Square

variable {t n : ℕ}

/-- The sign `1` off the mask of `i` and `-1` on it, averaged over the masks. -/
def dual (t : ℕ) (i : Fin 4) : E (dim t) := ∑ k, (if k = i then (-1:ℝ) else 1) • avgVec (mask t k)

theorem dual_abs (ht : 2 ≤ t) (i : Fin 4) (j : Fin (dim t)) : |dual t i j| ≤ 1/t^2 := by
  have h0 : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have e : dual t i j = ∑ k, (if k = i then (-1:ℝ) else 1) * (if j ∈ mask t k then ((t:ℝ)^2)⁻¹ else 0) := by
    simp only [dual, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, avgVec_apply, mask_card]
    push_cast; rfl
  rw [e]
  by_cases h : ∃ k, j ∈ mask t k
  · obtain ⟨k,hk⟩ := h
    rw [sum_eq_single k (fun l _ hl => by
      rw [if_neg fun h' => disjoint_left.mp (mask_disjoint t hl) h' hk, mul_zero]) (fun h => (h (mem_univ k)).elim),
      if_pos hk, abs_mul, abs_of_pos (by positivity : 0 < ((t:ℝ)^2)⁻¹), one_div]
    split_ifs <;> simp
  · rw [sum_eq_zero fun k _ => by rw [if_neg fun h' => h ⟨k,h'⟩, mul_zero], abs_zero]; positivity

theorem dual_point (ht : 2 ≤ t) (i j : Fin 4) :
    ⟪dual t i, point t j⟫ = if i = j then 2/(t*Real.sqrt 2) else 0 := by
  have h0 : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have r0 : (0:ℝ) < Real.sqrt 2 := by positivity
  have h1 : ∀ k, ⟪avgVec (mask t k), point t j⟫ = (if k = j then (-1:ℝ) else 1) * (1/(2*t*Real.sqrt 2)) := by
    intro k
    refine avgVec_inner (by rw [mask_card]; positivity) fun l hl => ?_
    have hll : l ≠ last t := fun h => mask_last t (by omega) k (h ▸ hl)
    rw [point_coord ht, if_neg hll]
    by_cases hk : k = j
    · subst hk; rw [if_pos hl, if_pos rfl]; field_simp
    · rw [if_neg fun h => disjoint_left.mp (mask_disjoint t hk) hl h, if_neg hk]; field_simp
  rw [dual, sum_inner]
  simp only [real_inner_smul_left, h1]
  have h2 : ∀ i j : Fin 4, ∑ k, (if k = i then (-1:ℝ) else 1) * ((if k = j then (-1:ℝ) else 1) * (1/(2*t*Real.sqrt 2))) =
      if i = j then 2/(t*Real.sqrt 2) else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four] <;> field_simp <;> norm_num
  exact h2 i j

/-- The bilinear form that is constant on pairs of the last three additions. -/
def form (t : ℕ) (ω : ℝ) (y z : E (dim t)) : ℝ :=
  ω * (∑ i : Fin 4, ∑ j : Fin 4, if i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j then ⟪dual t i, y⟫ * ⟪dual t j, z⟫ else 0)

def op (t : ℕ) (ω : ℝ) (z : E (dim t)) : E (dim t) :=
  ω • ∑ i : Fin 4, ∑ j : Fin 4, if i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j then ⟪dual t j, z⟫ • dual t i else 0

theorem op_inner (ω : ℝ) (y z : E (dim t)) : ⟪y, op t ω z⟫ = form t ω y z := by
  rw [op, form, inner_smul_right, inner_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [inner_smul_right, mul_comm, real_inner_comm (dual t i) y]
  · exact inner_zero_right _

theorem form_comm (ω : ℝ) (y z : E (dim t)) : form t ω y z = form t ω z y := by
  unfold form
  refine congrArg (ω * ·) ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j
  · rw [if_pos h, if_pos ⟨h.2.1,h.1,h.2.2.symm⟩, mul_comm]
  · rw [if_neg h, if_neg fun h' => h ⟨h'.2.1,h'.1,h'.2.2.symm⟩]

theorem form_point (ht : 2 ≤ t) (ω : ℝ) (i j : Fin 4) :
    form t ω (point t i) (point t j) = if i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j then 2*ω/t^2 else 0 := by
  have h0 : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have r2 : Real.sqrt 2^2 = 2 := Real.sq_sqrt (by norm_num)
  have h2 : (2/((t:ℝ)*Real.sqrt 2))*(2/(t*Real.sqrt 2)) = 2/t^2 := by
    rw [div_mul_div_comm, show (t:ℝ)*Real.sqrt 2*(t*Real.sqrt 2) = t^2*Real.sqrt 2^2 by ring, r2]
    field_simp
  rw [form]
  simp only [dual_point ht]
  rw [sum_eq_single i, sum_eq_single j]
  · rw [if_pos rfl, if_pos rfl, h2]
    split_ifs
    · ring
    · ring
  · intro l _ hl; rw [if_neg hl]; simp
  · simp
  · intro l _ hl; rw [if_neg hl]; simp
  · simp

theorem form_core (ht : 2 ≤ t) {ω : ℝ} (hω : 0 ≤ ω) {y z : E (dim t)} (hy : y ∈ cross (dim t)) (hz : z ∈ cross (dim t)) :
    |form t ω y z| ≤ 3*ω/t^4 := by
  have h0 : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have r2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  obtain ⟨⟨a,σ⟩,-,rfl⟩ := mem_image.mp hy
  obtain ⟨⟨b,τ⟩,-,rfl⟩ := mem_image.mp hz
  have h1 : ∀ i j, |⟪dual t i, vertex (a,σ)⟫ * ⟪dual t j, vertex (b,τ)⟫| ≤ 1/(2*t^4) := fun i j => by
    rw [abs_mul, inner_vertex_abs, inner_vertex_abs, div_mul_div_comm, r2,
      show 1/(2*(t:ℝ)^4) = 1/t^2*(1/t^2)/2 by field_simp]
    exact div_le_div_of_nonneg_right (mul_le_mul (dual_abs ht i a) (dual_abs ht j b) (abs_nonneg _) (by positivity)) two_pos.le
  rw [form, abs_mul, abs_of_nonneg hω]
  have h2 : |∑ i : Fin 4, ∑ j : Fin 4, if i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j then
      ⟪dual t i, vertex (a,σ)⟫ * ⟪dual t j, vertex (b,τ)⟫ else 0| ≤
      ∑ i : Fin 4, ∑ j : Fin 4, if i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j then 1/(2*(t:ℝ)^4) else 0 := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    split_ifs
    · exact h1 i j
    · rw [abs_zero]
  have h3 : (∑ i : Fin 4, ∑ j : Fin 4, if i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j then 1/(2*(t:ℝ)^4) else 0) = 3/(t:ℝ)^4 := by
    simp [Fin.sum_univ_four]; ring
  rw [h3] at h2
  refine (mul_le_mul_of_nonneg_left h2 hω).trans (le_of_eq ?_)
  ring

#print axioms form_core
#print axioms form_point

end ContactProofs.PaperA.Square
