/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Statements

/-! # The projection onto the negative restricted eigenspace -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℝ} {q : ℝ}

/-- Data of the matrix H=A+2I of the counterexample. -/
structure TripleScheme (H : Matrix ι ι ℝ) (q : ℝ) : Prop where
  size : (Fintype.card ι : ℝ) = q^3
  lower : 5 ≤ q
  symm : ∀ i j, H i j = H j i
  diag : ∀ i, H i i = 2
  off : ∀ i j, i ≠ j → H i j = 0 ∨ H i j = 1
  row : ∀ i, ∑ j, H i j = q^2 + q
  gram : ∀ i j, (∑ k, H i k * H j k) = (if i = j then q^2 else 0) + (q + 2)

def shiftH (H : Matrix ι ι ℝ) (q : ℝ) (i j : ι) := 1/q - H i j

/-- The J/q term removes the constant eigendirection. -/
def tripleProj (H : Matrix ι ι ℝ) (q : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => ((if j = i then q else 0) + shiftH H q i j) / (2*q)

namespace TripleScheme
variable (h : TripleScheme H q)
include h

theorem shifted (i j : ι) :
    (∑ k, shiftH H q i k * shiftH H q j k) = if i = j then q^2 else 0 := by
  have hq : q ≠ 0 := by linarith [h.lower]
  have he : (∑ k, shiftH H q i k * shiftH H q j k) =
      ∑ k, (1/q^2 - 1/q * H i k - 1/q * H j k + H i k * H j k) := by
    apply sum_congr rfl
    intro k _
    unfold shiftH
    ring
  rw [he,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,
    sum_const,card_univ,nsmul_eq_mul,h.size,h.row,h.row,h.gram]
  field_simp
  <;> ring

theorem proj_symm (i j : ι) : tripleProj H q i j = tripleProj H q j i := by
  simp only [tripleProj,Matrix.of_apply,shiftH]
  rw [h.symm i j]
  by_cases he : i = j
  · subst j; rfl
  · rw [if_neg he,if_neg (Ne.symm he)]

theorem proj_gram (i j : ι) :
    (∑ k, tripleProj H q i k * tripleProj H q j k) = tripleProj H q i j := by
  have hq : q ≠ 0 := by linarith [h.lower]
  have ha (i : ι) (f : ι → ℝ) :
      (∑ k, (if k = i then q else 0) * f k) = q*f i := by simp [ite_mul]
  have hb (i : ι) (f : ι → ℝ) :
      (∑ k, f k * (if k = i then q else 0)) = f i*q := by simp [mul_ite]
  simp only [tripleProj,Matrix.of_apply,div_mul_div_comm,← sum_div]
  simp only [add_mul,mul_add,sum_add_distrib]
  rw [ha,ha,hb,h.shifted]
  simp only [shiftH]
  rw [h.symm j i]
  by_cases he : i = j
  · subst j
    simp only [if_true]
    field_simp
    <;> ring
  · simp only [if_neg he,if_neg (Ne.symm he)]
    field_simp
    <;> ring

theorem proj_idempotent : tripleProj H q * tripleProj H q = tripleProj H q := by
  ext i j
  rw [Matrix.mul_apply,← h.proj_gram i j]
  exact sum_congr rfl (fun k _ => by rw [h.proj_symm k j])

theorem proj_trace : (tripleProj H q).trace = q*(q-1)^2/2 := by
  have hq : q ≠ 0 := by linarith [h.lower]
  have he (i : ι) : tripleProj H q i i = (q+(1/q-2))/(2*q) := by
    simp [tripleProj,shiftH,h.diag]
  rw [Matrix.trace]
  simp only [Matrix.diag_apply,he,sum_const,nsmul_eq_mul,card_univ,h.size]
  field_simp
  <;> ring

end TripleScheme
#print axioms TripleScheme.proj_idempotent
#print axioms TripleScheme.proj_trace

end ContactProofs.PaperA
