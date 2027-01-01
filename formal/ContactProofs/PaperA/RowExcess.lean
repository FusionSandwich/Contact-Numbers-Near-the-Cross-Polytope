/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.CenterColumn

/-! # Summing the positive parts of the row deficits -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℝ}

theorem positive_mean_cost (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) :
    let m := (Fintype.card ι : ℝ)
    max (m - ∑ j, r j) 0 * (∑ i, (1+r i)^2) ≤ m * (3*m + (r ⬝ᵥ r)) := by
  let m := (Fintype.card ι : ℝ)
  have hm : 0 ≤ m := by unfold m; positivity
  have hv : 0 ≤ r ⬝ᵥ r := sum_nonneg fun _ _ => mul_self_nonneg _
  have hsum : 0 ≤ ∑ j, r j := sum_nonneg fun j _ => hr j
  have he : (∑ i, (1+r i)^2) = m + 2*(∑ i, r i) + r ⬝ᵥ r := by
    simp only [add_sq,one_pow,mul_one,sum_add_distrib,← mul_sum,sum_const,
      nsmul_eq_mul,card_univ,dotProduct,m]
    simp only [sq,mul_one]
  change max (m - ∑ j, r j) 0 * (∑ i, (1+r i)^2) ≤ m * (3*m + (r ⬝ᵥ r))
  by_cases h : (∑ i, r i) ≤ m
  · exact mul_le_mul (max_le (by linarith) hm) (by linarith)
      (sum_nonneg fun i _ => sq_nonneg _) hm
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h)),zero_mul]
    positivity

theorem first_mean_cost (hs : B.IsHermitian) {ρ : ℝ}
    (hρ : rowSums B ⬝ᵥ (B *ᵥ rowSums B) ≤ ρ*(rowSums B ⬝ᵥ rowSums B)) :
    (∑ i, (1+rowSums B i)*(B *ᵥ rowSums B) i) ≤
      (1+ρ)*(rowSums B ⬝ᵥ rowSums B) := by
  simp only [add_mul,one_mul,sum_add_distrib,← rowSums_dot hs]
  exact add_le_add le_rfl hρ

/-- The two terms from the centered-column estimate together cost at
most (3+2ρ)u²+3, where u² is the mean square of the row sums. -/
theorem row_excess_sum (hc : CenteredPSD B) (hs : B.IsHermitian)
    (hb : ∀ i j, 0 ≤ B i j) (h0 : ∀ i, B i i = 0)
    (hm : 0 < (Fintype.card ι : ℝ)) {ρ : ℝ}
    (hρ : rowSums B ⬝ᵥ (B *ᵥ rowSums B) ≤ ρ*(rowSums B ⬝ᵥ rowSums B)) :
    (∑ i, rowExcess B i) ≤ (3+2*ρ)*((rowSums B ⬝ᵥ rowSums B)/(Fintype.card ι : ℝ))+3 := by
  let m := (Fintype.card ι : ℝ)
  let r := rowSums B
  have hm' : 0 < m := hm
  have h :
      (∑ i, m^2*rowExcess B i) ≤
      ∑ i, (2*m*((1+r i)*(B *ᵥ r) i) + max (m-∑ j, r j) 0 * (1+r i)^2) :=
    sum_le_sum fun i _ => centered_column hc hs hb h0 hm i
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at h
  have h₁ : 2*m*(∑ i, (1+r i)*(B *ᵥ r) i) ≤ 2*m*((1+ρ)*(r ⬝ᵥ r)) :=
    mul_le_mul_of_nonneg_left (first_mean_cost hs hρ) (by positivity)
  have h₂ : max (m-∑ j, r j) 0 * (∑ i, (1+r i)^2) ≤ m*(3*m + r ⬝ᵥ r) :=
    positive_mean_cost r (rowSums_nonneg hb)
  change (∑ i, rowExcess B i) ≤ (3+2*ρ)*((r ⬝ᵥ r)/m)+3
  rw [← mul_div_assoc,← sub_le_iff_le_add,le_div_iff₀ hm']
  apply le_of_mul_le_mul_left _ hm'
  linarith only [h,h₁,h₂]

#print axioms row_excess_sum

end ContactProofs.PaperA
