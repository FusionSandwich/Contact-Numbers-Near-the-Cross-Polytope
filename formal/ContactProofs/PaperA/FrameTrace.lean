/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Statements

/-! # The trace bound for a finite family of vectors -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

open Matrix
open scoped RealInnerProductSpace
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem trace_diagonal_bound (B : Matrix ι ι ℝ) (h : ∀ i j, B i j = B j i) :
    trace B ^ 2 ≤ (Fintype.card ι : ℝ) * trace (B * B) := by
  have hh := sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1:ℝ)) (fun i => B i i)
  have hc : trace B ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, B i i ^ 2 := by
    simpa [trace] using hh
  refine hc.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [trace]
  refine sum_le_sum fun i _ => ?_
  rw [diag_apply,Matrix.mul_apply,sq]
  apply single_le_sum (f := fun j => B i j * B j i) _ (mem_univ i)
  intro j _
  rw [h i j]
  exact mul_self_nonneg _

theorem frame_trace {d : ℕ} (p : ι → E d) :
    (∑ i, ⟪p i,p i⟫)^2 ≤ (d:ℝ) * ∑ i, ∑ j, ⟪p i,p j⟫^2 := by
  let A : Matrix ι (Fin d) ℝ := fun i k => p i k
  have hs (i j) : (Aᵀ * A) i j = (Aᵀ * A) j i := by
    simp only [Matrix.mul_apply,Matrix.transpose_apply]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have hg (i j) : (A * Aᵀ) i j = ⟪p i,p j⟫ := by
    change (∑ k, p i k * p j k) = _
    rw [real_inner_comm (p j) (p i)]
    simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,star_trivial,Pi.star_apply]
  have ht : trace (Aᵀ * A) = ∑ i, ⟪p i,p i⟫ := by
    rw [Matrix.trace_mul_comm,trace]
    exact sum_congr rfl fun i _ => hg i i
  have hq : trace (Aᵀ * A * (Aᵀ * A)) = ∑ i, ∑ j, ⟪p i,p j⟫^2 := by
    have hu : trace (Aᵀ * A * (Aᵀ * A)) = trace (A * Aᵀ * (A * Aᵀ)) := by
      rw [← Matrix.mul_assoc,Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [hu,trace]
    refine sum_congr rfl fun i _ => ?_
    rw [diag_apply,Matrix.mul_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [hg,hg,real_inner_comm (p i) (p j),sq]
  have hb := trace_diagonal_bound _ hs
  rwa [Fintype.card_fin,ht,hq] at hb

#print axioms frame_trace

end ContactProofs.PaperA
