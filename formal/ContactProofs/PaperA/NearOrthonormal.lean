/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Congruences

/-! # Vectors with almost orthonormal Gram matrix are near an orthonormal basis -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ}

/-- The linear map sending the standard basis to `h`. -/
def columns (h : Fin d → E d) : E d →ₗ[ℝ] E d where
  toFun x := ∑ i, x i • h i
  map_add' x y := by simp [add_smul, sum_add_distrib]
  map_smul' c x := by simp [mul_smul, smul_sum]

theorem columns_single (h : Fin d → E d) (i : Fin d) :
    columns h (EuclideanSpace.single i 1) = h i := by
  simp [columns, PiLp.single_apply]

theorem sum_basis_sq (b : OrthonormalBasis (Fin d) ℝ (E d)) (c : Fin d → ℝ) :
    ‖∑ k, c k • b k‖ ^ 2 = ∑ k, c k ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum]
  simp [sq]

/-- Polar decomposition, column by column. -/
theorem near_orthonormal (h : Fin d → E d) (hi : Function.Injective (columns h)) :
    ∃ u : OrthonormalBasis (Fin d) ℝ (E d), ∀ i,
      ‖h i - u i‖ ^ 2 ≤ ∑ j, (⟪h j, h i⟫ - if j = i then 1 else 0) ^ 2 := by
  let T := columns h
  let A := LinearMap.adjoint T ∘ₗ T
  have hA : A.IsSymmetric := by
    intro x y
    simp only [A, LinearMap.comp_apply]
    rw [LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]
  have hf : Module.finrank ℝ (E d) = d := by simp [E]
  let v := hA.eigenvectorBasis hf
  let l := hA.eigenvalues hf
  have hv : ∀ k, A (v k) = l k • v k := fun k => hA.apply_eigenvectorBasis hf k
  have hTT : ∀ j k, ⟪T (v j), T (v k)⟫ = if j = k then l k else 0 := by
    intro j k
    have h1 : ⟪v j, A (v k)⟫ = ⟪T (v j), T (v k)⟫ := by
      simp only [A, LinearMap.comp_apply]
      rw [LinearMap.adjoint_inner_right]
    rw [← h1, hv, real_inner_smul_right, orthonormal_iff_ite.mp v.orthonormal]
    split <;> simp
  have hl : ∀ k, 0 < l k := by
    intro k
    have h1 := hTT k k
    rw [if_pos rfl, real_inner_self_eq_norm_sq] at h1
    rw [← h1]
    have h2 : T (v k) ≠ 0 := fun he => by
      have := hi (he.trans (map_zero T).symm)
      have h3 := v.orthonormal.1 k
      rw [this, norm_zero] at h3
      norm_num at h3
    positivity
  let s := fun k => Real.sqrt (l k)
  have hs : ∀ k, 0 < s k := fun k => Real.sqrt_pos.mpr (hl k)
  have hss : ∀ k, s k * s k = l k := fun k => Real.mul_self_sqrt (hl k).le
  let w := fun k => (s k)⁻¹ • T (v k)
  have hw : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    intro j k
    simp only [w]
    rw [real_inner_smul_left, real_inner_smul_right, hTT]
    by_cases hjk : j = k
    · subst hjk
      rw [if_pos rfl, if_pos rfl, ← hss]
      field_simp [(hs j).ne']
    · simp [hjk]
  let W : OrthonormalBasis (Fin d) ℝ (E d) := OrthonormalBasis.mk hw (by
    rw [hw.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [hf])])
  have hW : ∀ k, W k = w k := fun k => by simp [W]
  let U : E d ≃ₗᵢ[ℝ] E d := v.equiv W (Equiv.refl _)
  have hU : ∀ k, U (v k) = w k := fun k => by simp [U, hW]
  refine ⟨(EuclideanSpace.basisFun (Fin d) ℝ).map U, fun i => ?_⟩
  let e : E d := EuclideanSpace.single i 1
  have he : ∑ k, ⟪v k, e⟫ • v k = e := v.sum_repr' e
  have hTv : ∀ k, T (v k) = s k • w k := fun k => by
    simp only [w]
    rw [smul_smul, mul_inv_cancel₀ (hs k).ne', one_smul]
  have h1 : h i - (EuclideanSpace.basisFun (Fin d) ℝ).map U i =
      ∑ k, (⟪v k, e⟫ * (s k - 1)) • W k := by
    have h2 : h i = T e := (columns_single h i).symm
    have h3 : (EuclideanSpace.basisFun (Fin d) ℝ).map U i = U e := by simp [e]
    rw [h2, h3]
    nth_rewrite 1 [← he]
    nth_rewrite 2 [← he]
    rw [map_sum, map_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [map_smul, map_smul, hU, hTv, hW, ← smul_sub, mul_smul, sub_smul, one_smul]
  rw [h1, sum_basis_sq]
  have h4 : ∀ j, ⟪h j, h i⟫ - (if j = i then 1 else 0) = (A e - e) j := by
    intro j
    have h5 : (A e) j = ⟪(EuclideanSpace.single j 1 : E d), A e⟫ := by
      simp [EuclideanSpace.inner_single_left]
    have h6 : ⟪(EuclideanSpace.single j 1 : E d), A e⟫ = ⟪h j, h i⟫ := by
      simp only [A, LinearMap.comp_apply]
      rw [LinearMap.adjoint_inner_right]
      simp only [T, e]
      rw [columns_single, columns_single]
    rw [PiLp.sub_apply, h5, h6]
    simp [e, PiLp.single_apply]
  have h7 : ∑ j, (⟪h j, h i⟫ - if j = i then 1 else 0) ^ 2 = ‖A e - e‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine sum_congr rfl fun j _ => ?_
    rw [h4]
    simp
  have h8 : A e - e = ∑ k, (⟪v k, e⟫ * (l k - 1)) • v k := by
    have h9 : A e = ∑ k, ⟪v k, e⟫ • A (v k) := by
      conv_lhs => rw [← he]
      rw [map_sum]
      exact sum_congr rfl fun k _ => map_smul _ _ _
    have h10 : ∑ k, (⟪v k, e⟫ * (l k - 1)) • v k =
        ∑ k, ⟪v k, e⟫ • A (v k) - ∑ k, ⟪v k, e⟫ • v k := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [hv, ← smul_sub, mul_smul, sub_smul, one_smul]
    rw [h10, ← h9, he]
  rw [h7, h8, sum_basis_sq]
  refine sum_le_sum fun k _ => ?_
  rw [mul_pow, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [← hss]
  have : (s k * s k - 1)^2 = (s k - 1)^2 * (s k + 1)^2 := by ring
  rw [this]
  exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (by linarith [hs k]))

#print axioms near_orthonormal

end ContactProofs.PaperA
