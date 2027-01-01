/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.CenterShift

/-! # Lower bound for the mean square of the row sums -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℝ}

theorem dot_unit_bound (x r : ι → ℝ) (hx : x ⬝ᵥ x = 1) :
    (r ⬝ᵥ x)^2 ≤ r ⬝ᵥ r := by
  let a := r ⬝ᵥ x
  have hh : 0 ≤ (r-a • x) ⬝ᵥ (r-a • x) := sum_nonneg fun _ _ => mul_self_nonneg _
  rw [sub_dotProduct,smul_dotProduct,dotProduct_sub,dotProduct_sub,
    dotProduct_smul,dotProduct_smul,hx,dotProduct_comm x r] at hh
  simp only [smul_eq_mul,a] at hh
  linarith

/-- The first centered inequality in the trimming argument. No positivity
assumption on the entries of the eigenvector is required. -/
theorem centered_eigenvector (hc : CenteredPSD B) (hs : B.IsHermitian)
    (hm : 0 < (Fintype.card ι : ℝ)) {ρ : ℝ} (x : ι → ℝ)
    (hx : x ⬝ᵥ x = 1) (he : B *ᵥ x = ρ • x) :
    let m := (Fintype.card ι : ℝ)
    let s := ∑ i, x i
    m^2*(ρ-1) ≤ (2*m*ρ-m-(∑ i, rowSums B i))*s^2 := by
  have hdot : rowSums B ⬝ᵥ x = ρ * ∑ i, x i := by
    rw [rowSums_dot hs,he]
    simp only [Pi.smul_apply,smul_eq_mul,mul_sum]
  have hen : energy B x = 1-ρ := by
    rw [energy,sub_mulVec,one_mulVec,dotProduct_sub,he,dotProduct_smul,hx,smul_eq_mul,mul_one]
  have h := hc.recenter hs hm x
  try dsimp only at h ⊢
  rw [hdot,hen] at h
  linarith only [h]

/-- ρ(ρ−1) ≤ 2u² with u² the mean square row sum. -/
theorem perron_lower (hc : CenteredPSD B) (hs : B.IsHermitian) (hb : ∀ i j, 0 ≤ B i j)
    (hm : 0 < (Fintype.card ι : ℝ)) {ρ : ℝ} (hp : 0 < ρ)
    (x : ι → ℝ) (hx : x ⬝ᵥ x = 1) (he : B *ᵥ x = ρ • x) :
    ρ*(ρ-1) ≤ 2*((rowSums B ⬝ᵥ rowSums B)/(Fintype.card ι : ℝ)) := by
  let m := (Fintype.card ι : ℝ)
  have hm' : 0 < m := hm
  have hh := centered_eigenvector hc hs hm x hx he
  have hdot : rowSums B ⬝ᵥ x = ρ * ∑ i, x i := by
    rw [rowSums_dot hs,he]
    simp only [Pi.smul_apply,smul_eq_mul,mul_sum]
  have hv := dot_unit_bound x (rowSums B) hx
  rw [hdot,mul_pow] at hv
  have hsum : 0 ≤ ∑ i, rowSums B i := sum_nonneg fun i _ => rowSums_nonneg hb i
  have h₁ : m^2*(ρ-1) ≤ 2*m*ρ*(∑ i, x i)^2 := by
    refine hh.trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have h₂ := mul_le_mul_of_nonneg_left h₁ hp.le
  have h₃ := mul_le_mul_of_nonneg_left hv hm'.le
  have h₄ : ρ*(ρ-1)*m ≤ 2*(rowSums B ⬝ᵥ rowSums B) := by
    apply le_of_mul_le_mul_left _ hm'
    linarith only [h₂,h₃]
  rw [← mul_div_assoc,le_div_iff₀ hm]
  exact h₄

#print axioms perron_lower

end ContactProofs.PaperA
