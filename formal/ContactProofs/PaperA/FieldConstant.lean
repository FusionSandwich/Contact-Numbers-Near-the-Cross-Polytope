/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.PathConstant

/-! # Lower bounds for displacement constants from velocity fields -/

open Classical Finset Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d n f : ℕ}

/-- Squared distances along `p + t u + t² w`. -/
theorem bent_sq (a b u v w x : E d) (t : ℝ) :
    dist (a + t • u + t^2 • w) (b + t • v + t^2 • x) ^ 2 = dist a b ^ 2 + 2*⟪a-b, u-v⟫*t +
      (‖u-v‖^2 + 2*⟪a-b, w-x⟫)*t^2 + (2*⟪u-v, w-x⟫*t + ‖w-x‖^2*t^2)*t^2 := by
  rw [dist_eq_norm, dist_eq_norm,
    show a + t • u + t^2 • w - (b + t • v + t^2 • x) = ((a-b) + t • (u-v)) + t^2 • (w-x) by module,
    norm_add_sq_real, norm_add_sq_real, inner_add_left]
  simp only [real_inner_smul_left, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

theorem bent_limit (p u w : Fin n → E d) :
    Tendsto (fun (t:ℝ) i => p i + t • u i + t^2 • w i) (𝓝[>] 0) (𝓝 p) := by
  have h : Continuous fun (t:ℝ) (i : Fin n) => p i + t • u i + t^2 • w i := by fun_prop
  have := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simpa using this

/-- A remainder is eventually below a positive constant. -/
theorem eventually_small (A B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), |A*t + B*t^2| ≤ ε := by
  have h : Continuous fun t : ℝ => |A*t + B*t^2| := by fun_prop
  have h1 := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, abs_zero] at h1
  exact h1.eventually_le_const hε

/-- A field with residuals at most `κ` on the contacts and rate `M` on another pair. -/
theorem linear_constant {p : Fin (n+1) → E d} (hf : (pairsL 0 p).card = f) (hs : SepL p)
    (hi : IsolatedL f p) {u : Fin (n+1) → E d} {κ M : ℝ} (hκ : 0 < κ) (hκM : 48*κ ≤ M)
    (hc : ∀ i j, dist (p i) (p j) = 1 → |⟪p i - p j, u i - u j⟫| ≤ κ) {a b : Fin (n+1)}
    (hab : dist (p a) (p b) ^ 2 ≤ 3) (hM : M ≤ |⟪p a - p b, u a - u b⟫|)
    {C : ℝ} (h : NearWith C 1 f p) : M ≤ 240 * (C * κ) := by
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have hM0 : 0 < M := by linarith
  have key := path_constant_dilated hf hi (bent_limit p u 0) one_pos (κ := 3*κ) (by positivity)
    (M := M) (fun e he => ?_) hab ?_ ?_ (α := 1) (by norm_num) h
  · rw [Real.rpow_one] at key; linarith
  · obtain ⟨h1,h2⟩ := mem_pairsL.mp he
    have h3 : dist (p e.1) (p e.2) = 1 :=
      (hs.contact h1.ne).mp (by simpa using h2)
    filter_upwards [hpos,eventually_small (‖u e.1 - u e.2‖^2) 0 hκ] with t ht h4
    simp only [Pi.zero_apply]
    rw [bent_sq, h3]
    simp only [sub_self, inner_zero_right, norm_zero]
    have h5 := hc _ _ h3
    rw [show (1:ℝ)^2 + 2*⟪p e.1 - p e.2, u e.1 - u e.2⟫*t + (‖u e.1 - u e.2‖^2 + 2*0)*t^2 +
      (2*0*t + 0^2*t^2)*t^2 - 1 = (2*⟪p e.1 - p e.2, u e.1 - u e.2⟫ + (‖u e.1 - u e.2‖^2*t + 0*t^2))*t by ring,
      abs_mul, abs_of_pos ht, pow_one]
    refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) ht.le
    rw [abs_mul, abs_two]; linarith
  · filter_upwards [hpos,eventually_small (‖u a - u b‖^2) 0 hM0] with t ht h4
    simp only [Pi.zero_apply]
    rw [bent_sq]
    simp only [sub_self, inner_zero_right, norm_zero]
    rw [show dist (p a) (p b)^2 + 2*⟪p a - p b, u a - u b⟫*t + (‖u a - u b‖^2 + 2*0)*t^2 +
      (2*0*t + 0^2*t^2)*t^2 - dist (p a) (p b)^2 =
      (2*⟪p a - p b, u a - u b⟫ + (‖u a - u b‖^2*t + 0*t^2))*t by ring, abs_mul, abs_of_pos ht]
    refine mul_le_mul_of_nonneg_right ?_ ht.le
    have h5 := abs_sub_abs_le_abs_sub (2*⟪p a - p b, u a - u b⟫) (-(‖u a - u b‖^2*t + 0*t^2))
    rw [abs_neg, sub_neg_eq_add, abs_mul, abs_two] at h5
    linarith
  · filter_upwards [hpos] with t ht
    rw [pow_one]; nlinarith

/-- A motion whose second-order residuals are at most `κ` on the contacts, with rate `M` on
another pair. -/
theorem quadratic_constant {p : Fin (n+1) → E d} (hf : (pairsL 0 p).card = f) (hs : SepL p)
    (hi : IsolatedL f p) {u w : Fin (n+1) → E d} {κ M : ℝ} (hκ : 0 < κ) (hM0 : 0 < M)
    (h1 : ∀ i j, dist (p i) (p j) = 1 → ⟪p i - p j, u i - u j⟫ = 0)
    (h2 : ∀ i j, dist (p i) (p j) = 1 → |‖u i - u j‖^2 + 2*⟪p i - p j, w i - w j⟫| ≤ κ)
    {a b : Fin (n+1)} (hab : dist (p a) (p b) ^ 2 ≤ 3) (hM : M ≤ |⟪p a - p b, u a - u b⟫|)
    {C : ℝ} (h : NearWith C (1/2) f p) : M ≤ 20 * (C * Real.sqrt (8*κ)) := by
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have key := path_constant_dilated hf hi (bent_limit p u w) two_pos (κ := 2*κ) (by positivity)
    (M := M) (fun e he => ?_) hab ?_ ?_ (α := 1/2) (by norm_num) h
  · rw [← Real.sqrt_eq_rpow, show 4*(2*κ) = 8*κ by ring] at key; exact key
  · obtain ⟨h3,h4⟩ := mem_pairsL.mp he
    have h3 : dist (p e.1) (p e.2) = 1 :=
      (hs.contact h3.ne).mp (by simpa using h4)
    filter_upwards [hpos,eventually_small (2*⟪u e.1 - u e.2, w e.1 - w e.2⟫) (‖w e.1 - w e.2‖^2) hκ] with t ht h4
    rw [bent_sq, h3, h1 _ _ h3]
    have h5 := h2 _ _ h3
    set A := ‖u e.1 - u e.2‖^2 + 2*⟪p e.1 - p e.2, w e.1 - w e.2⟫
    set B := 2*⟪u e.1 - u e.2, w e.1 - w e.2⟫*t + ‖w e.1 - w e.2‖^2*t^2
    rw [show (1:ℝ)^2 + 2*0*t + A*t^2 + B*t^2 - 1 = (A+B)*t^2 by ring, abs_mul, abs_of_pos (pow_pos ht 2)]
    refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) (pow_pos ht 2).le
    linarith
  · set A := ‖u a - u b‖^2 + 2*⟪p a - p b, w a - w b⟫ with hA
    filter_upwards [hpos,eventually_small A 0 (ε := M/2) (by linarith),
      eventually_small (2*⟪u a - u b, w a - w b⟫) (‖w a - w b‖^2) (ε := M/2) (by linarith),
      eventually_small 1 0 one_pos] with t ht h4 h5 h6
    rw [bent_sq, ← hA]
    set B := 2*⟪u a - u b, w a - w b⟫*t + ‖w a - w b‖^2*t^2 with hB
    set I := ⟪p a - p b, u a - u b⟫
    have ht1 : t ≤ 1 := by
      have := (abs_le.mp h6).2; linarith
    rw [show dist (p a) (p b)^2 + 2*I*t + A*t^2 + B*t^2 - dist (p a) (p b)^2 =
      (2*I + ((A*t + 0*t^2) + B*t))*t by ring, abs_mul, abs_of_pos ht]
    refine mul_le_mul_of_nonneg_right ?_ ht.le
    have h7 := abs_sub_abs_le_abs_sub (2*I) (-((A*t + 0*t^2) + B*t))
    rw [abs_neg, sub_neg_eq_add, abs_mul, abs_two] at h7
    have h8 : |B*t| ≤ M/2 := by
      rw [abs_mul, abs_of_pos ht]
      have := mul_le_mul_of_nonneg_left ht1 (abs_nonneg B)
      linarith
    have h9 := abs_add_le (A*t + 0*t^2) (B*t)
    linarith
  · filter_upwards [hpos,eventually_small (32*κ) 0 hM0] with t ht h4
    have := (abs_le.mp h4).2
    nlinarith

#print axioms linear_constant
#print axioms quadratic_constant

end ContactProofs.PaperA
