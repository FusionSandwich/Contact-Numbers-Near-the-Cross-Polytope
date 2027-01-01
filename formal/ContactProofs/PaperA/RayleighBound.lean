/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Eigenvalues

/-! # Spectral comparisons for scaling the trimmed matrix -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

open Matrix Unitary
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℝ} {M : ℝ}

theorem real_rayleigh (hs : B.IsHermitian) (hM : ∀ i, hs.eigenvalues i ≤ M)
    (x : ι → ℝ) : x ⬝ᵥ (B *ᵥ x) ≤ M*(x ⬝ᵥ x) := by
  have hw : B = conjStarAlgAut ℝ _ hs.eigenvectorUnitary (diagonal hs.eigenvalues) := by
    simpa using hs.spectral_theorem
  have he : M • (1 : Matrix ι ι ℝ) - B = conjStarAlgAut ℝ _ hs.eigenvectorUnitary
      (diagonal fun i => M - hs.eigenvalues i) := by
    have hm : diagonal (fun _ : ι => M) = M • (1 : Matrix ι ι ℝ) := by
      ext i j
      by_cases h : i = j <;> simp [diagonal_apply,Matrix.one_apply,h]
    rw [← diagonal_sub (fun _ : ι => M) hs.eigenvalues,hm,map_sub,map_smul,map_one,← hw]
  have hp : (M • (1 : Matrix ι ι ℝ) - B).PosSemidef := by
    rw [he]
    simp [isUnit_coe.posSemidef_star_right_conjugate_iff,posSemidef_diagonal_iff,hM]
  have ht : 0 ≤ x ⬝ᵥ ((M • (1 : Matrix ι ι ℝ) - B) *ᵥ x) := by
    simpa using hp.dotProduct_mulVec_nonneg x
  rw [sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul] at ht
  exact sub_nonneg.mp ht

theorem eigen_unit (hs : B.IsHermitian) (i : ι) :
    ⇑(hs.eigenvectorBasis i) ⬝ᵥ ⇑(hs.eigenvectorBasis i) = 1 := by
  have he (j : ι) : ⇑(hs.eigenvectorBasis i) ⬝ᵥ ⇑(hs.eigenvectorBasis j) =
      if j = i then (1 : ℝ) else 0 := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct] using
      (orthonormal_iff_ite.mp hs.eigenvectorBasis.orthonormal j i)
  exact (he i).trans (if_pos rfl)

/-- The same upper bound controls the absolute values for a nonnegative
symmetric matrix. This avoids an extra eigenvector selection. -/
theorem negative_bound (hs : B.IsHermitian) (hb : ∀ i j, 0 ≤ B i j)
    (hM : ∀ i, hs.eigenvalues i ≤ M) (i : ι) : -M ≤ hs.eigenvalues i := by
  let x : ι → ℝ := ⇑(hs.eigenvectorBasis i)
  let y := fun j => |x j|
  have hx : x ⬝ᵥ x = 1 := eigen_unit hs i
  have hy : y ⬝ᵥ y = 1 := by
    rw [← hx]
    simp only [dotProduct,y,← sq,sq_abs]
  have he : B *ᵥ x = hs.eigenvalues i • x := hs.mulVec_eigenvectorBasis i
  have h : -(x ⬝ᵥ (B *ᵥ x)) ≤ y ⬝ᵥ (B *ᵥ y) := by
    simp only [mulVec,dotProduct,mul_sum,← sum_neg_distrib]
    refine sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
    exact (neg_le_abs _).trans_eq (by rw [abs_mul,abs_mul,abs_of_nonneg (hb j k)] <;> rfl)
  rw [he,dotProduct_smul,smul_eq_mul,hx,mul_one] at h
  have hu := real_rayleigh hs hM y
  rw [hy,mul_one] at hu
  linarith

theorem CenteredPSD.scale (hc : CenteredPSD B) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    CenteredPSD (t • B) := by
  intro x hx
  have h := hc x hx
  have hsq : 0 ≤ x ⬝ᵥ x := sum_nonneg fun _ _ => mul_self_nonneg _
  rw [energy,sub_mulVec,one_mulVec,dotProduct_sub] at h
  rw [energy,sub_mulVec,one_mulVec,dotProduct_sub,smul_mulVec,dotProduct_smul,smul_eq_mul]
  linarith only [mul_nonneg ht h,mul_nonneg (sub_nonneg.mpr hu) hsq]

#print axioms real_rayleigh
#print axioms negative_bound
#print axioms CenteredPSD.scale

end ContactProofs.PaperA
