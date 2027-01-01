/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.ManyConstants
import ContactProofs.PaperA.PerronLower
import ContactProofs.PaperA.RowExcess

/-! # Exclusion of the trimming threshold for a scaled matrix -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℝ}

/-- Cauchy–Schwarz on any prescribed support for the row. -/
theorem sparse_row (B : Matrix ι ι ℝ) (i : ι) (S : Finset ι)
    (hs : ∀ j ∉ S, B i j = 0) :
    (rowSums B i)^2 ≤ S.card * rowSq B i := by
  have he : (∑ j ∈ S, B i j) = rowSums B i := by
    rw [rowSums_apply]
    exact sum_subset (subset_univ _) (fun j _ hj => hs j hj)
  have h := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun j => B i j)
  have hsq : (∑ j ∈ S, B i j ^ 2) = rowSq B i :=
    sum_subset (subset_univ _) (fun j _ hj => by rw [hs j hj]; norm_num)
  simpa only [one_mul,one_pow,he,sum_const,nsmul_eq_mul,mul_one,hsq] using h

theorem sparse_total (D : ℝ) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hD : ∀ i, a i ≤ D) (hs : ∀ i, (rowSums B i)^2 ≤ a i * rowSq B i) :
    rowSums B ⬝ᵥ rowSums B ≤ (∑ i, a i) + D*(∑ i, rowExcess B i) := by
  rw [dotProduct,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← sq]
  have hg := mul_le_mul_of_nonneg_left
    (show rowSq B i-1 ≤ rowExcess B i from le_max_left _ _) (ha i)
  have hh := mul_le_mul_of_nonneg_right (hD i) (show 0 ≤ rowExcess B i from le_max_right _ _)
  linarith only [hs i,hg,hh]

/-- A scaled trimmed matrix whose largest eigenvalue is exactly
5√L/2 would satisfy incompatible bounds on its mean square row sum. -/
theorem no_crossing (hc : CenteredPSD B) (hs : B.IsHermitian)
    (hb : ∀ i j, 0 ≤ B i j) (h0 : ∀ i, B i i = 0)
    {n r : ℝ} (hn : 0 < n) (hr : 0 ≤ r) (hL : 3 ≤ r^2)
    (hm : 99/100*n ≤ (Fintype.card ι : ℝ))
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hD : ∀ i, a i ≤ n/(13*r))
    (hdeg : (∑ i, a i) ≤ n*r^2) (hsp : ∀ i, (rowSums B i)^2 ≤ a i * rowSq B i)
    (x : ι → ℝ) (hx : x ⬝ᵥ x = 1) (he : B *ᵥ x = (5/2*r) • x)
    (hρ : rowSums B ⬝ᵥ (B *ᵥ rowSums B) ≤ (5/2*r)*(rowSums B ⬝ᵥ rowSums B)) : False := by
  have hp : 0 < r := by nlinarith
  have hm' : 0 < (Fintype.card ι : ℝ) := by linarith
  let m := (Fintype.card ι : ℝ)
  let v := rowSums B ⬝ᵥ rowSums B
  let u := v/m
  have hv : 0 ≤ v := sum_nonneg fun i _ => mul_self_nonneg _
  have hu : 0 ≤ u := div_nonneg hv hm'.le
  have heq : u*m = v := div_mul_cancel₀ v hm'.ne'
  have hlo : (5/2*r)*(5/2*r-1) ≤ 2*u := perron_lower hc hs hb hm' (by positivity) x hx he
  have hg : (∑ i, rowExcess B i) ≤ (3+2*(5/2*r))*u+3 :=
    row_excess_sum hc hs hb h0 hm' hρ
  have h₁ : v ≤ n*r^2 + n/(13*r)*((3+2*(5/2*r))*u+3) :=
    (sparse_total _ a ha hD hsp).trans
      (add_le_add hdeg (mul_le_mul_of_nonneg_left hg (by positivity)))
  have h₂ : u*(99/100*n) ≤ v := (mul_le_mul_of_nonneg_left hm hu).trans_eq heq
  have h₃ := mul_le_mul_of_nonneg_right (h₂.trans h₁) (show 0 ≤ 13*r by positivity)
  rw [add_mul,mul_right_comm (n/(13*r)),div_mul_cancel₀ _ (by positivity)] at h₃
  apply crossing_impossible hL hr hlo
  apply le_of_mul_le_mul_left _ hn
  linarith only [h₃]

#print axioms sparse_row
#print axioms no_crossing

end ContactProofs.PaperA
