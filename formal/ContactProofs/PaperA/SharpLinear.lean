/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.SharpField
import ContactProofs.PaperA.PolyThree
import ContactProofs.PaperA.RobustTwo

/-! # The displacement constant at `2d+2` and `2d+3` has order `d^{3/2}` -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d n f : ℕ} {X : Finset (E d)}

theorem hybrid_apply (e : Fin d) (k : ℕ) (i : Fin d) :
    hybrid e k i = (if i = e then hybridU d k else hybridT d k) / Real.sqrt 2 := rfl

/-- The scalar product of the companion or a cap with a velocity that is constant off `e`. -/
theorem normal_inner (e : Fin d) (y : E d) (μ : ℝ) :
    ⟪y, (WithLp.toLp 2 fun i => if i = e then (1:ℝ) else μ : E d)⟫ = μ * ∑ i, y i + (1-μ) * y e := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  have : ∀ i, (if i = e then (1:ℝ) else μ) * y i = μ * y i + if i = e then (1-μ)*y i else 0 := fun i => by
    split_ifs <;> ring
  rw [sum_congr rfl fun i _ => this i, sum_add_distrib, ← mul_sum, sum_ite_eq' univ e, if_pos (mem_univ _)]

theorem cap_coord (s : Finset (Fin d)) (i : Fin d) :
    cap s i = (if i ∈ s then -capUnit d else capUnit d) / Real.sqrt 2 := by
  rw [cap, site_apply, capVector]

theorem cap_total (s : Finset (Fin d)) :
    ∑ i, cap s i = capUnit d * (d - 2*s.card) / Real.sqrt 2 := by
  simp only [cap_coord, ← sum_div]
  congr 1
  have : ∀ i, (if i ∈ s then -capUnit d else capUnit d) = capUnit d - if i ∈ s then 2*capUnit d else 0 :=
    fun i => by split_ifs <;> ring
  rw [sum_congr rfl fun i _ => this i, sum_sub_distrib, sum_ite_mem, univ_inter, sum_const, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  ring

theorem hybrid_total (e : Fin d) (k : ℕ) :
    ∑ i, hybrid e k i = ((d-1)*hybridT d k + hybridU d k) / Real.sqrt 2 := by
  simp only [hybrid_apply, ← sum_div]
  congr 1
  have : ∀ i, (if i = e then hybridU d k else hybridT d k) = hybridT d k +
      if i = e then hybridU d k - hybridT d k else 0 := fun i => by split_ifs <;> ring
  rw [sum_congr rfl fun i _ => this i, sum_add_distrib, sum_ite_eq' univ e, if_pos (mem_univ _), sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem residual_small {μ A c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1/10) (hμ : |μ| ≤ c/10) (h0 : 0 ≤ A)
    (h1 : A ≤ 2+2*c) : |μ - μ*A - c + c*μ| ≤ 2*c := by
  have h2 : |μ - μ*A - c + c*μ| ≤ |μ| + |μ| * A + c + c * |μ| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul c, abs_of_pos hc0]
    have h3 := abs_sub (μ - μ*A) c
    have h4 := abs_sub μ (μ*A)
    rw [abs_of_pos hc0] at h3
    rw [abs_mul, abs_of_nonneg h0] at h4
    linarith
  have h5 : |μ| * A ≤ c/10*3 := mul_le_mul hμ (by linarith) h0 (by linarith)
  have h6 : c * |μ| ≤ c*1 := mul_le_mul_of_nonneg_left (by linarith) hc0.le
  have h7 : c * |μ| ≤ 1/10*(c/10) := mul_le_mul hc1 hμ (abs_nonneg _) (by norm_num)
  linarith

set_option maxHeartbeats 800000 in
/-- Parameters of the corrected field. -/
theorem companion_numbers (hd : 1000 ≤ d) {k : ℕ} (hk : threshold d - 1 < k ∧ (k:ℝ) < threshold d) :
    ∃ μ ω : ℝ, |μ| ≤ 1/2 ∧ μ*((d-1)*hybridT d k) + hybridU d k = μ ∧
      (μ - capUnit d*(μ*(d-2*k) + 1 - μ)) / Real.sqrt 2 + 4*ω*hybridT d k*capUnit d = 0 ∧
      |ω| ≤ Real.sqrt d := by
  have hdR : (1000:ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨hT,hU⟩ := hybrid_interior (by omega : 2 ≤ d) hk
  have he := hybrid_equation (by omega : 2 ≤ d) k
  have hc := unit_equation (by omega : 1 ≤ d)
  have hc0 := unit_pos (by omega : 1 ≤ d)
  have hcr := unit_mul (by omega : 1 ≤ d)
  have ht := threshold_eq d
  set T := hybridT d k
  set U := hybridU d k
  set c := capUnit d
  set r := capRoot d
  have hU2 : U^2 < T^2 := by rw [← sq_abs]; exact pow_lt_pow_left₀ hU (abs_nonneg _) two_ne_zero
  have hTd : 1 + 2*T ≤ d*T^2 := by nlinarith
  have hcT : c ≤ T := by
    by_contra! h
    nlinarith [mul_pos hT hc0]
  have hdc : 30 ≤ d*c := by
    by_contra! h
    have h1 : 1 ≤ d*c*c := by nlinarith
    have h2 : 1 ≤ 30*c := by nlinarith
    nlinarith
  have hP : 29 ≤ (d-1)*T := by
    have : d*c ≤ d*T := mul_le_mul_of_nonneg_left hcT (by linarith)
    by_contra! h
    have : T ≤ 1 := by
      by_contra! h1
      nlinarith
    linarith
  have hc1 : c ≤ 1/10 := by
    by_contra! h
    nlinarith
  set P := (d-1)*T with hPd
  have hP1 : 0 < P - 1 := by linarith
  let μ := -U/(P-1)
  have hμ : μ*P + U = μ := by simp only [μ]; field_simp; ring
  have hμ1 : |μ| * (d-1) ≤ 2 := by
    simp only [μ]
    rw [abs_div, abs_neg, abs_of_pos hP1, div_mul_eq_mul_div, div_le_iff₀ hP1]
    have : |U| * (d-1) ≤ T*(d-1) := mul_le_mul_of_nonneg_right hU.le (by linarith)
    have : T*(d-1) = P := by rw [hPd]; ring
    linarith
  have hμ0 := abs_nonneg μ
  have hμd : |μ| ≤ c/10 := by
    have h1 : |μ| * d ≤ 2.1 := by nlinarith
    by_contra! h
    nlinarith
  have hrc : 0 ≤ c*(d-2*k) ∧ c*(d-2*k) ≤ 2 + 2*c := by
    have h1 : (d:ℝ) - 2*k ≤ 2*r := by linarith [hk.1]
    have h2 : 0 ≤ (d:ℝ) - 2*k := by
      have h3 := root_gt_one (by omega : 1 ≤ d)
      have : 2*r - 2 ≤ (d:ℝ) - 2*k := by linarith [hk.2]
      linarith
    refine ⟨mul_nonneg hc0.le h2,?_⟩
    have := mul_le_mul_of_nonneg_left h1 hc0.le
    linarith
  let ρ := μ - c*(μ*(d-2*k) + 1 - μ)
  have hρ : |ρ| ≤ 2*c := by
    have h1 : ρ = μ - μ*(c*(d-2*k)) - c + c*μ := by simp only [ρ]; ring
    rw [h1]
    exact residual_small hc0 hc1 hμd hrc.1 hrc.2
  have hs : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := by linarith
  refine ⟨μ,-(ρ/Real.sqrt 2/(4*T*c)),?_,hμ,?_,?_⟩
  · linarith
  · change ρ / Real.sqrt 2 + _ = 0
    field_simp
    ring
  · have hsd : 1 ≤ Real.sqrt d * T := by
      have h1 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) d)
      have h0 : 0 ≤ Real.sqrt d*T := by positivity
      refine (pow_le_pow_iff_left₀ zero_le_one h0 two_ne_zero).mp ?_
      rw [mul_pow, h1]; linarith
    rw [abs_neg, abs_div, abs_div, abs_of_pos hs0, abs_of_pos (by positivity : 0 < 4*T*c),
      div_div, div_le_iff₀ (by positivity)]
    calc |ρ| ≤ 2*c := hρ
      _ ≤ 1*(1*(4*c)) := by linarith
      _ ≤ (Real.sqrt d*T)*(Real.sqrt 2*(4*c)) := by gcongr
      _ = _ := by ring

#print axioms companion_numbers

end ContactProofs.PaperA
