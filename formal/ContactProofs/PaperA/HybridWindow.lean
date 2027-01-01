/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.HybridParameters

/-! # The strict sign-count interval in the hybrid construction -/

noncomputable section
namespace ContactProofs.PaperA

variable {d k : ℕ}

/-- Necessity of the interval in `eq:hybrid-sol`. Together with
`hybrid_interior` this gives both directions, including the open endpoints. -/
theorem hybrid_window (hd : 2 ≤ d) (ht : 0 < hybridT d k)
    (hu : |hybridU d k| < hybridT d k) :
    threshold d - 1 < k ∧ (k : ℝ) < threshold d := by
  have hp := den_pos hd k
  have hL : 0 < delta d k := by
    have he := mul_pos ht hp
    rw [t_mul_den hd] at he
    linarith
  have hr := root_gt_one (d := d) (by omega)
  obtain ⟨h₁, h₂⟩ := abs_lt.mp hu
  have hlow := mul_lt_mul_of_pos_right h₁ hp
  have hhigh := mul_lt_mul_of_pos_right h₂ hp
  rw [neg_mul, t_mul_den hd, u_mul_den hd] at hlow
  rw [u_mul_den hd, t_mul_den hd] at hhigh
  apply (delta_window d k).mp
  constructor
  · by_contra! h
    have hsq : (delta d k + 1) ^ 2 ≤ capRoot d ^ 2 := by
      exact pow_le_pow_left₀ (by linarith) (by linarith) _
    nlinarith [root_sq d]
  · by_contra! h
    have hsq : capRoot d ^ 2 ≤ (delta d k - 1) ^ 2 := by
      exact pow_le_pow_left₀ (by linarith) (by linarith) _
    nlinarith [root_sq d]

/-- There is exactly one allowed integer in the nonintegral case, and
none at all when the threshold is integral. -/
theorem hybrid_sign_count (hd : 5 ≤ d) :
    (0 < hybridT d k ∧ |hybridU d k| < hybridT d k) ↔
      ¬ Values.OddSquare d ∧ k = ⌊threshold d⌋₊ := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  constructor
  · rintro ⟨ht,hu⟩
    obtain ⟨hl,hr⟩ := hybrid_window hd2 ht hu
    constructor
    · intro ho
      obtain ⟨n,hn⟩ := (threshold_integral hd1).mpr ho
      rw [hn] at hl hr
      have h1 : k < n := by exact_mod_cast hr
      have h2 : (n : ℝ) < (k : ℝ) + 1 := by linarith
      have h3 : n < k + 1 := by exact_mod_cast h2
      omega
    · have h1 := Nat.floor_le (threshold_pos hd1).le
      have h2 := Nat.lt_floor_add_one (threshold d)
      have h3 : (k : ℝ) < (⌊threshold d⌋₊ : ℝ) + 1 := by linarith
      have h4 : (⌊threshold d⌋₊ : ℝ) < (k : ℝ) + 1 := by linarith
      have h5 : k < ⌊threshold d⌋₊ + 1 := by exact_mod_cast h3
      have h6 : ⌊threshold d⌋₊ < k + 1 := by exact_mod_cast h4
      omega
  · rintro ⟨ho,rfl⟩
    exact hybrid_interior hd2 (threshold_floor hd ho).2.2

#print axioms hybrid_sign_count

end ContactProofs.PaperA
