/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.ManyTrace

/-! # The polynomial estimate for the fourth moment -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℝ}

/-- A single inequality handling the eigenvalue one, the ordinary
spectrum and the possible outlier. -/
theorem fourth_polynomial {x R : ℝ} (hr : 1 ≤ R) (hl : -R ≤ x) (hu : x ≤ R) :
    (1-x^2)^2 ≤ (R+1) * (2 + 3*x - x^3 - (if x = 1 then 4 else 0)) +
      (if 1 < x then (R+1)*R^3 + R^4 else 0) := by
  by_cases he : x = 1
  · subst x
    norm_num
  rw [if_neg he]
  by_cases hx : 1 < x
  · rw [if_pos hx]
    have h3 : x^3 ≤ R^3 := pow_le_pow_left₀ (by linarith) hu 3
    have hs : (x^2 - 1)^2 ≤ (R^2)^2 :=
      pow_le_pow_left₀ (by nlinarith) (by nlinarith) 2
    have hp := mul_nonneg (show 0 ≤ R+1 by linarith) (show 0 ≤ 2+3*x-x^3+R^3 by linarith)
    linarith only [hp,hs]
  · rw [if_neg hx]
    have hx' := le_of_not_gt hx
    have h : 0 ≤ (R+1)*(2-x)-(1-x)^2 := by
      nlinarith [mul_nonneg (show 0 ≤ R+x by linarith) (show 0 ≤ 2-x by linarith)]
    linarith only [mul_nonneg h (sq_nonneg (1+x))]

theorem fourth_sum (f : ι → ℝ) {R : ℝ} (hr : 1 ≤ R)
    (hb : ∀ i, -R ≤ f i ∧ f i ≤ R) (hz : (∑ i, f i) = 0)
    (h3 : 0 ≤ ∑ i, f i ^ 3) (hout : (univ.filter (fun i => 1 < f i)).card ≤ 1) :
    (∑ i, (1-f i ^ 2)^2) ≤ (R+1) * (2*(Fintype.card ι : ℝ) -
      4*((univ.filter (fun i => f i = 1)).card : ℝ) + R^3) + R^4 := by
  have h := sum_le_sum (s := univ) (fun i _ => fourth_polynomial hr (hb i).1 (hb i).2)
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,sum_sub_distrib,sum_add_distrib,← mul_sum,
    hz,sum_const,nsmul_eq_mul,card_univ,← sum_filter,← sum_filter,sum_const,
    nsmul_eq_mul,sum_const,nsmul_eq_mul] at h
  have hR : 0 < R := by linarith
  have hout' : ((univ.filter (fun i => 1 < f i)).card : ℝ) ≤ 1 := by exact_mod_cast hout
  have ho := mul_le_mul_of_nonneg_right hout' (show 0 ≤ (R+1)*R^3+R^4 by positivity)
  have hp := mul_nonneg (show 0 ≤ R+1 by positivity) h3
  linarith only [h,ho,hp]

/-- First inequality in equation (many-four). -/
theorem fourth_moment {d q : ℕ} (hs : B.IsHermitian) (h0 : ∀ i, B i i = 0)
    (hb : ∀ i j, 0 ≤ B i j) (hc : CenteredPSD B) (hm : 2*d ≤ Fintype.card ι + q)
    (hk : Fintype.card ι - d - 2 ≤ Module.finrank ℝ (1-B).mulVecLin.ker)
    {R : ℝ} (hr : 1 ≤ R) (hrho : ∀ i, -R ≤ hs.eigenvalues i ∧ hs.eigenvalues i ≤ R) :
    (∑ i, ∑ j, ((1-B^2 : Matrix ι ι ℝ) i j)^2) ≤ (R+1) * (2*(q : ℝ)+8+R^3) + R^4 := by
  have hz : (∑ i, hs.eigenvalues i) = 0 := by
    rw [← many_trace hs]
    simp [trace,h0]
  have h3 := cube_nonnegative hb
  rw [many_trace_cube hs] at h3
  rw [many_fourth hs]
  refine (fourth_sum _ hr hrho hz h3 (hc.at_most_one hs)).trans ?_
  rw [← multiplicity_one hs]
  refine add_le_add ?_ le_rfl
  have h : 2 * Fintype.card ι ≤ 2*q + 8 + 4 * Module.finrank ℝ (1-B).mulVecLin.ker := by omega
  have h' : 2 * (Fintype.card ι : ℝ) - 4 * (Module.finrank ℝ (1-B).mulVecLin.ker : ℝ) ≤
      2*(q : ℝ)+8 := by
    rw [sub_le_iff_le_add]
    exact_mod_cast h
  exact mul_le_mul_of_nonneg_left (add_le_add h' le_rfl) (by linarith)

#print axioms fourth_sum
#print axioms fourth_moment

end ContactProofs.PaperA
