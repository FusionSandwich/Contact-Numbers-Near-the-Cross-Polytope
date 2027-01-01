/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.SquareLower
import ContactProofs.PaperA.SquareSharp

/-! # The odd-square example: the local constant has order `d` -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA.Square

variable {t n : ℕ}

/-- The second-order correction: a multiple of each addition, and the operator with opposite signs
on poles and additions. -/
def correction (t : ℕ) (ω : ℝ) (β : Fin 4 → ℝ) (y : E (dim t)) : E (dim t) :=
  if y ∈ cross (dim t) then op t ω y
  else -((∑ i, if y = point t i then 2*t/(2*t+1)*β i^2 else 0) • y) - op t ω y

variable (ht : 2 ≤ t)
include ht

theorem correction_point (ω : ℝ) (β : Fin 4 → ℝ) (i : Fin 4) : correction t ω β (point t i) =
    -((2*t/(2*t+1)*β i^2) • point t i) - op t ω (point t i) := by
  rw [correction, if_neg (point_not_core ht i), sum_eq_single i, if_pos rfl]
  · intro j _ hj
    exact if_neg fun h => hj (point_injective ht h).symm
  · simp

theorem residual_core {ω : ℝ} (hω : 0 ≤ ω) (β : Fin 4 → ℝ) {y z : E (dim t)} (hy : y ∈ cross (dim t)) (hz : z ∈ cross (dim t)) :
    |‖flex t β y - flex t β z‖^2 + 2*⟪y - z, correction t ω β y - correction t ω β z⟫| ≤ 24*ω/t^4 := by
  rw [flex_core ht β hy, flex_core ht β hz, correction, correction, if_pos hy, if_pos hz]
  have h1 := abs_le.mp (form_core ht hω hy hy)
  have h2 := abs_le.mp (form_core ht hω hy hz)
  have h3 := abs_le.mp (form_core ht hω hz hz)
  simp only [inner_sub_left, inner_sub_right, op_inner, form_comm ω z y, sub_self, norm_zero]
  have e : 24*ω/t^4 = 8*(3*ω/t^4) := by ring
  rw [e, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

theorem residual_mixed {ω : ℝ} (hω : 0 ≤ ω) (β : Fin 4 → ℝ) (i : Fin 4) {z : E (dim t)} (hz : z ∈ cross (dim t))
    (h1 : dist (point t i) z = 1) :
    |‖flex t β (point t i) - flex t β z‖^2 + 2*⟪point t i - z, correction t ω β (point t i) - correction t ω β z⟫|
      ≤ 24*ω/t^4 := by
  have h0 : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have h4 : ‖(EuclideanSpace.single (last t) 1 : E (dim t))‖ = 1 := by simp
  rw [flex_core ht β hz, flex_point ht, correction_point ht, correction, if_pos hz, sub_zero, norm_smul, mul_pow, h4,
    Real.norm_eq_abs, sq_abs, one_pow, mul_one]
  have h2 : ⟪point t i - z, point t i⟫ = (2*t+1)/(4*t) := by
    have h3 : ‖z‖^2 = 1/2 := by
      have h5 : ∀ k : Fin (dim t), ‖axis k‖^2 = 1/2 := fun k => by
        rw [← real_inner_self_eq_norm_sq, axis, EuclideanSpace.inner_single_right]
        simp only [PiLp.single_apply, if_true, conj_trivial]
        rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num
      obtain ⟨k,rfl | rfl⟩ := mem_cross.mp hz
      · exact h5 k
      · rw [norm_neg]; exact h5 k
    have h4 := norm_sub_sq_real (point t i) z
    rw [← dist_eq_norm, h1, h3, point_norm ht] at h4
    rw [inner_sub_left, real_inner_self_eq_norm_sq, point_norm ht, real_inner_comm]
    field_simp at h4 ⊢
    linarith
  have h5 := abs_le.mp (form_core ht hω hz hz)
  have h6 : form t ω (point t i) (point t i) = 0 := by rw [form_point ht, if_neg (by simp)]
  have e : β i^2 + 2*⟪point t i - z, -((2*t/(2*t+1)*β i^2) • point t i) - op t ω (point t i) - op t ω z⟫ =
      2*form t ω z z := by
    rw [inner_sub_right, inner_sub_right, inner_neg_right, inner_smul_right, h2]
    simp only [inner_sub_left, op_inner]
    rw [h6, form_comm ω z (point t i)]
    field_simp
    ring
  rw [e, abs_mul, abs_two]
  have e2 : 24*ω/t^4 = 8*(3*ω/t^4) := by ring
  have h7 := form_core ht hω hz hz
  have h8 := (abs_nonneg _).trans h7
  linarith

theorem residual_points (ω : ℝ) (β : Fin 4 → ℝ) {i j : Fin 4} (hij : i ≠ j) :
    ‖flex t β (point t i) - flex t β (point t j)‖^2 +
      2*⟪point t i - point t j, correction t ω β (point t i) - correction t ω β (point t j)⟫ =
    (β i^2 + β j^2)/(2*t+1) - 2*β i*β j + if i ≠ 0 ∧ j ≠ 0 then 8*ω/t^2 else 0 := by
  have h0 : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have h4 : ‖(EuclideanSpace.single (last t) 1 : E (dim t))‖ = 1 := by simp
  rw [flex_point ht, flex_point ht, correction_point ht, correction_point ht, ← sub_smul, norm_smul, mul_pow, h4,
    Real.norm_eq_abs, sq_abs, one_pow, mul_one]
  have h5 : ‖point t i - point t j‖ = 1 := by rw [← dist_eq_norm]; exact point_touch ht hij
  have h6 := norm_sub_sq_real (point t i) (point t j)
  rw [h5, point_norm ht, point_norm ht] at h6
  have e3 : ⟪point t i - point t j, point t i⟫ = 1/2 := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, point_norm ht, real_inner_comm]; linarith
  have e4 : ⟪point t i - point t j, point t j⟫ = -(1/2) := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, point_norm ht]; linarith
  have h7 : ∀ i, form t ω (point t i) (point t i) = 0 := fun i => by rw [form_point ht, if_neg (by simp)]
  have h8 : form t ω (point t i) (point t j) = if i ≠ 0 ∧ j ≠ 0 then 2*ω/t^2 else 0 := by
    rw [form_point ht]; simp [hij]
  have h9 : ⟪point t i - point t j, op t ω (point t i) - op t ω (point t j)⟫ = -2*form t ω (point t i) (point t j) := by
    simp only [inner_sub_left, inner_sub_right, op_inner]
    rw [h7, h7, form_comm ω (point t j) (point t i)]; ring
  rw [show -((2*t/(2*t+1)*β i^2) • point t i) - op t ω (point t i) - (-((2*t/(2*t+1)*β j^2) • point t j) - op t ω (point t j)) =
      (2*t/(2*t+1)*β j^2) • point t j - (2*t/(2*t+1)*β i^2) • point t i - (op t ω (point t i) - op t ω (point t j)) by abel,
    inner_sub_right, h9, inner_sub_right, inner_smul_right, inner_smul_right, e3, e4, h8]
  split_ifs <;> field_simp <;> ring

/-- The speeds and the coefficient that remove all residuals between additions. -/
theorem speeds : ∃ (β : Fin 4 → ℝ) (ω : ℝ), β 0 = 1 ∧ 0 ≤ ω ∧ ω ≤ 1/16 ∧ ∀ i j : Fin 4, i ≠ j →
    (β i^2 + β j^2)/(2*t+1) - 2*β i*β j + (if i ≠ 0 ∧ j ≠ 0 then 8*ω/t^2 else 0) = 0 := by
  have h2 : (2:ℝ) ≤ t := by exact_mod_cast ht
  set s : ℝ := 2*t+1 with hs
  have hs5 : 5 ≤ s := by rw [hs]; linarith
  have hs0 : 0 < s := by linarith
  have hr := Real.sq_sqrt (show 0 ≤ s^2 - 1 by nlinarith)
  have hr0 := Real.sqrt_nonneg (s^2-1)
  set r := Real.sqrt (s^2-1)
  let τ := s - r
  have hτ : 1 + τ^2 = 2*s*τ := by simp only [τ]; linear_combination hr
  have hrs : r ≤ s := by nlinarith
  have hτ0 : 0 ≤ τ := by simp only [τ]; linarith
  have hτ1 : s*τ ≤ 1 := by
    have : τ ≤ s := by simp only [τ]; linarith
    nlinarith
  refine ⟨fun i => if i = 0 then 1 else τ,τ^2*(1-1/s)*t^2/4,rfl,?_,?_,?_⟩
  · have : 1/s ≤ 1 := by rw [div_le_one hs0]; linarith
    have : 0 ≤ 1 - 1/s := by linarith
    positivity
  · have h3 : (s*τ)^2 ≤ 1 := pow_le_one₀ (by positivity) hτ1
    have h4 : 4*(t:ℝ)^2 ≤ s^2 := by rw [hs]; nlinarith
    have h5 : 4*(τ^2*t^2) ≤ 1 := by
      calc 4*(τ^2*t^2) = τ^2*(4*t^2) := by ring
        _ ≤ τ^2*s^2 := mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
        _ = (s*τ)^2 := by ring
        _ ≤ 1 := h3
    have h6 : 0 ≤ 1/s := by positivity
    have h7 : 0 ≤ τ^2*t^2 := by positivity
    have h8 : τ^2*(1-1/s)*t^2/4 = τ^2*t^2/4 - τ^2*t^2*(1/s)/4 := by ring
    rw [h8]
    have := mul_nonneg h7 h6
    linarith
  · have ht0 : (t:ℝ) ≠ 0 := by positivity
    have a1 : (1 + τ^2)/s - 2*τ = 0 := by rw [hτ]; field_simp; ring
    have a2 : (τ^2+τ^2)/s - 2*τ*τ + 8*(τ^2*(1-1/s)*t^2/4)/t^2 = 0 := by field_simp; ring
    intro i j hij
    by_cases hi : i = 0
    · have hj : j ≠ 0 := fun h => hij (hi.trans h.symm)
      simp only [hi, hj, if_true, if_false, ne_eq, not_true_eq_false, false_and, one_pow, mul_one]
      linarith
    · by_cases hj : j = 0
      · simp only [hi, hj, if_true, if_false, ne_eq, not_true_eq_false, and_false, one_pow, mul_one]
        rw [add_comm]; rw [add_comm (τ^2)]; linarith
      · simp only [hi, hj, if_false, ne_eq, not_false_eq_true, and_self, if_true]
        exact a2

/-- Every constant in the local estimate is at least a multiple of `d`. -/
theorem lower_constant {p : Fin (n+1) → E (dim t)} (hp : SepL p) (hX : univ.image p = config t) {C : ℝ}
    (h : NearWith C (1/2) (fourValue (dim t)) p) : dim t ≤ 1000 * C := by
  have h2 : (2:ℝ) ≤ t := by exact_mod_cast ht
  have h0 : (0:ℝ) < t := by linarith
  obtain ⟨β,ω,hβ,hω,hω1,hres⟩ := speeds ht
  have hm : ∀ i, p i ∈ config t := fun i => hX ▸ mem_image_of_mem _ (mem_univ i)
  have hf : (pairsL 0 p).card = fourValue (dim t) := by rw [← hp.contacts, hX, config_contacts ht]
  have hsec : SecondRigidL p := (second_iff hp.injective).mp (by rw [hX]; exact (square_example ht).2.2.2.2.1)
  have hz1 : point t 0 ∈ univ.image p := by rw [hX]; exact (mem_config _).mpr (Or.inr ⟨0,rfl⟩)
  have hz2 : axis (last t) ∈ univ.image p := by
    rw [hX]; exact mem_union_left _ (mem_cross.mpr ⟨_,Or.inl rfl⟩)
  obtain ⟨a,-,ha⟩ := mem_image.mp hz1
  obtain ⟨b,-,hb⟩ := mem_image.mp hz2
  have hax : axis (last t) ∈ cross (dim t) := mem_cross.mpr ⟨_,Or.inl rfl⟩
  have key := quadratic_constant (u := fun i => flex t β (p i)) (w := fun i => correction t ω β (p i)) hf hp
    (isolated_of_second hp hf hsec) (κ := 2/t^4) (M := 1/2) (by positivity) (by norm_num)
    (fun i j hij => flex_motion ht β _ (hm i) _ (hm j) hij) (fun i j hij => ?_) (a := a) (b := b) ?_ ?_ h
  · have h3 : Real.sqrt (8*(2/(t:ℝ)^4)) = 4/t^2 := by
      rw [show 8*(2/(t:ℝ)^4) = (4/t^2)^2 by field_simp; norm_num]
      exact Real.sqrt_sq (by positivity)
    rw [h3] at key
    have h4 : (t:ℝ)^2 ≤ 160*C := by
      have := mul_le_mul_of_nonneg_right key (show 0 ≤ 2*(t:ℝ)^2 by positivity)
      have e : 20*(C*(4/(t:ℝ)^2))*(2*t^2) = 160*C := by field_simp; ring
      rw [e] at this
      linarith
    have h5 : (dim t : ℝ) = 4*t^2+4*t+1 := by exact_mod_cast dim_eq t
    rw [h5]; nlinarith
  · have hk : 24*ω/(t:ℝ)^4 ≤ 2/t^4 := div_le_div_of_nonneg_right (by linarith) (by positivity)
    rcases (mem_config _).mp (hm i) with g1 | ⟨k,g1⟩ <;> rcases (mem_config _).mp (hm j) with g2 | ⟨l,g2⟩
    · exact (residual_core ht hω β g1 g2).trans hk
    · rw [g2] at hij ⊢
      rw [norm_sub_rev, ← neg_sub (point t l), ← neg_sub (correction t ω β (point t l)), inner_neg_neg]
      exact (residual_mixed ht hω β l g1 (by rw [dist_comm]; exact hij)).trans hk
    · rw [g1] at hij ⊢
      exact (residual_mixed ht hω β k g2 hij).trans hk
    · rw [g1, g2] at hij ⊢
      have hkl : k ≠ l := fun h => by rw [h, dist_self] at hij; norm_num at hij
      rw [residual_points ht ω β hkl, hres k l hkl, abs_zero]; positivity
  · have h3 : ⟪point t 0, axis (last t)⟫ = 0 := by
      rw [axis, EuclideanSpace.inner_single_right, point_last]; simp
    have h5 : ‖axis (last t)‖^2 = 1/2 := by
      rw [← real_inner_self_eq_norm_sq, axis, EuclideanSpace.inner_single_right]
      simp only [PiLp.single_apply, if_true, conj_trivial]
      rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [ha, hb, dist_eq_norm, norm_sub_sq_real, h3, h5, point_norm ht]
    have : ((t:ℝ)+1)/(2*t) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  · rw [ha, hb, flex_point ht, flex_core ht β hax, sub_zero, hβ, one_smul, EuclideanSpace.inner_single_right,
      PiLp.sub_apply, point_last, axis, PiLp.single_apply, if_pos rfl]
    simp only [zero_sub, conj_trivial, one_mul, mul_one, abs_neg]
    have r0 : (0:ℝ) < Real.sqrt 2 := by positivity
    rw [abs_of_pos (by positivity)]
    apply one_div_le_one_div_of_le r0
    rw [Real.sqrt_le_left (by norm_num)]; norm_num

/-- Theorem `th:sharp` at the odd squares: the local constant in the square-root estimate lies between
`d/1000` and `30 d`. -/
theorem square_order {p : Fin (n+1) → E (dim t)} (hp : SepL p) (hX : univ.image p = config t) :
    NearWith (30*dim t) (1/2) (fourValue (dim t)) p ∧
      ∀ C, NearWith C (1/2) (fourValue (dim t)) p → dim t ≤ 1000 * C :=
  ⟨upper_constant ht hp hX,fun _ h => lower_constant ht hp hX h⟩

#print axioms square_order

end ContactProofs.PaperA.Square
