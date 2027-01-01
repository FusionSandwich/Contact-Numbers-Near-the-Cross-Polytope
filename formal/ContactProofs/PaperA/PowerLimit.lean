/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.PowerSizes

/-! # The ratio d divided by j to the power three halves -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

open Filter Topology

theorem order_tendsto : Tendsto fieldOrder atTop atTop := by
  refine tendsto_atTop_mono (f := fun n : ℕ => (2:ℕ)^n) ?_
    (tendsto_pow_atTop_atTop_of_one_lt (by decide))
  intro n
  unfold fieldOrder
  rw [pow_add]
  omega

theorem extra_tendsto : Tendsto fieldExtra atTop atTop := by
  refine tendsto_atTop_mono ?_ order_tendsto
  intro n
  unfold fieldExtra
  omega

theorem normalized_ratio {q d j : ℝ} (hp : 0 < q) (hd : 2*d+j=q^3)
    (hj : j = q^2+3*q) :
    d/(j*Real.sqrt j) =
      (1-q⁻¹-3*(q⁻¹)^2)/(2*(1+3*q⁻¹)*Real.sqrt (1+3*q⁻¹)) := by
  have he : j = q^2*(1+3*q⁻¹) := by rw [hj]; field_simp <;> ring
  have hs : Real.sqrt j = q * Real.sqrt (1+3*q⁻¹) := by
    rw [he,Real.sqrt_mul (sq_nonneg q),Real.sqrt_sq hp.le]
  have ht : 2*d = q^3-q^2-3*q := by linarith
  have hu : 1-q⁻¹-3*(q⁻¹)^2 = 2*d/q^3 := by
    rw [ht]
    field_simp
    <;> ring
  rw [hs,he,hu]
  field_simp
  <;> ring

theorem field_limit :
    Tendsto (fun i => (fieldDim i : ℝ) /
      ((fieldExtra i : ℝ)*Real.sqrt (fieldExtra i))) atTop (𝓝 (1/2)) := by
  let a := fun i => (fieldOrder i : ℝ)⁻¹
  have hq : Tendsto (fun i => (fieldOrder i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp order_tendsto
  have ha : Tendsto a atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hq
  have h1 : Tendsto (fun i => 1 + 3*a i) atTop (𝓝 (1 + 3*(0:ℝ))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul ha)
  have h2 : Tendsto (fun i => 1 - a i - 3*(a i)^2) atTop (𝓝 (1 - 0 - 3*(0:ℝ)^2)) :=
    (tendsto_const_nhds.sub ha).sub (tendsto_const_nhds.mul (ha.pow 2))
  have h := h2.div (((tendsto_const_nhds (x := (2:ℝ))).mul h1).mul h1.sqrt) (by norm_num)
  have he (n : ℕ) : (fieldDim n : ℝ) / ((fieldExtra n : ℝ)*Real.sqrt (fieldExtra n)) =
      (1-a n-3*(a n)^2)/(2*(1+3*a n)*Real.sqrt (1+3*a n)) := by
    have hpos : 0 < fieldOrder n := lt_of_lt_of_le (by decide) (field_order_ge n)
    exact normalized_ratio (by exact_mod_cast hpos) (field_size_real n) (by simp [fieldExtra])
  simp_rw [he]
  have h' : Tendsto (fun i => (1-a i-3*(a i)^2)/(2*(1+3*a i)*Real.sqrt (1+3*a i))) atTop
      (𝓝 ((1 - 0 - 3*(0:ℝ)^2)/(2*(1+3*0)*Real.sqrt (1+3*0)))) := h
  simpa only [mul_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,add_zero,Real.sqrt_one,mul_one]
    using h'

#print axioms extra_tendsto
#print axioms field_limit

end ContactProofs.PaperA
