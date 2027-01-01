/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Eigenvalues

/-! # Trace and Frobenius identities for the quadratic dimension bound -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

open Matrix Unitary
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℝ}

theorem trace_unitary (U : unitary (Matrix ι ι ℝ)) (A : Matrix ι ι ℝ) :
    trace (conjStarAlgAut ℝ _ U A) = trace A := by
  rw [conjStarAlgAut_apply,trace_mul_cycle,coe_star_mul_self,one_mul]

theorem many_trace (hs : B.IsHermitian) : trace B = ∑ i, hs.eigenvalues i := by
  have h : B = conjStarAlgAut ℝ _ hs.eigenvectorUnitary (diagonal hs.eigenvalues) := by
    simpa using hs.spectral_theorem
  exact (congrArg trace h).trans ((trace_unitary _ _).trans (trace_diagonal _))

theorem many_trace_cube (hs : B.IsHermitian) :
    trace (B * B * B) = ∑ i, hs.eigenvalues i ^ 3 := by
  have h : B = conjStarAlgAut ℝ _ hs.eigenvectorUnitary (diagonal hs.eigenvalues) := by
    simpa using hs.spectral_theorem
  have he : B * B * B = conjStarAlgAut ℝ _ hs.eigenvectorUnitary
      (diagonal fun i => hs.eigenvalues i * hs.eigenvalues i * hs.eigenvalues i) := by
    rw [← diagonal_mul_diagonal,← diagonal_mul_diagonal,map_mul,map_mul,← h]
  refine (congrArg trace he).trans ((trace_unitary _ _).trans ?_)
  rw [trace_diagonal]
  simp only [pow_succ,pow_zero,one_mul]

theorem cube_nonnegative (hb : ∀ i j, 0 ≤ B i j) : 0 ≤ trace (B * B * B) := by
  rw [trace]
  apply sum_nonneg
  intro i _
  rw [diag_apply,Matrix.mul_apply]
  apply sum_nonneg
  intro j _
  apply mul_nonneg _ (hb j i)
  rw [Matrix.mul_apply]
  exact sum_nonneg fun k _ => mul_nonneg (hb _ _) (hb _ _)

theorem trace_square_entries (hs : B.IsHermitian) :
    trace (B * B) = ∑ i, ∑ j, B i j ^ 2 := by
  rw [trace]
  apply sum_congr rfl
  intro i _
  rw [diag_apply,Matrix.mul_apply]
  apply sum_congr rfl
  intro j _
  have he : B j i = B i j := by simpa using hs.apply i j
  rw [he,sq]

theorem diagonal_frobenius (hs : B.IsHermitian) (U : unitary (Matrix ι ι ℝ))
    (f : ι → ℝ) (h : B = conjStarAlgAut ℝ _ U (diagonal f)) :
    (∑ i, ∑ j, B i j ^ 2) = ∑ i, f i ^ 2 := by
  rw [← trace_square_entries hs,h,← map_mul,trace_unitary,diagonal_mul_diagonal,trace_diagonal]
  simp only [sq]

theorem many_square (hs : B.IsHermitian) :
    (∑ i, ∑ j, B i j ^ 2) = ∑ i, hs.eigenvalues i ^ 2 :=
  diagonal_frobenius hs hs.eigenvectorUnitary hs.eigenvalues (by simpa using hs.spectral_theorem)

/-- The fourth moment on the left of equation (many-four). -/
theorem many_fourth (hs : B.IsHermitian) :
    (∑ i, ∑ j, ((1-B^2 : Matrix ι ι ℝ) i j)^2) = ∑ i, (1-hs.eigenvalues i ^ 2)^2 := by
  have h : B = conjStarAlgAut ℝ _ hs.eigenvectorUnitary (diagonal hs.eigenvalues) := by
    simpa using hs.spectral_theorem
  apply diagonal_frobenius (isHermitian_one.sub (hs.pow 2)) hs.eigenvectorUnitary
    (fun i => 1-hs.eigenvalues i ^ 2)
  simp only [sq]
  rw [← diagonal_sub (fun _ : ι => (1 : ℝ)) (fun i => hs.eigenvalues i * hs.eigenvalues i),
    diagonal_one,← diagonal_mul_diagonal,map_sub,map_one,map_mul,← h]

#print axioms many_trace_cube
#print axioms many_square
#print axioms many_fourth

end ContactProofs.PaperA
