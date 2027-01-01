/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.TriangleRational

/-! # The four integer obstructions to contact between two one-axis misses -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d m k : ℕ} {b : ℝ}

theorem no_integer_between (k m : ℕ) {x : ℝ} (hl : 0 < x) (hu : x < 1)
    (he : (k:ℝ) + x = m) : False := by
  have ha : k < m := by exact_mod_cast (show (k:ℝ) < m by linarith)
  have hb : m < k+1 := by exact_mod_cast (show (m:ℝ) < k+1 by linarith)
  omega

namespace TriangleData
variable (h : TriangleData d m b)
include h

theorem exclude_same (k : ℕ) : (delta d m + b - 1)^2 ≠ 2*(k:ℝ) := by
  intro he
  have hr := h.rational_same he
  have hf := h.frac_half hr
  obtain ⟨hl,hu⟩ := h.signed_small hr
  have ht := h.square_identity
  have h₁ : (m:ℝ) < k := by nlinarith
  have h₂ : (k:ℝ) < m+1 := by nlinarith
  have hm : m < k := by exact_mod_cast h₁
  have hk : k < m+1 := by exact_mod_cast h₂
  omega

theorem exclude_different (k z : ℕ) (hz : z ≤ 2) :
    (k:ℝ) + (threshold d-m) + z*b ≠ m := by
  intro he
  interval_cases z
  · exact no_integer_between k m (sub_pos.mpr h.low)
      (show threshold d-m < 1 by linarith [h.high]) (by norm_num at he; exact he)
  · exact no_integer_between k m h.fraction_one.1 h.fraction_one.2 (by push_cast at he; linarith)
  · push_cast at he
    have hr := h.rational_two he
    have hf := h.frac_half hr
    obtain ⟨hl,hu⟩ := h.signed_small hr
    exact no_integer_between k m (show 0 < threshold d-m+2*b by linarith)
      (by linarith) (by linarith)

/-- Contact in the scaled variables is impossible, both for a common
free axis and for different free axes. -/
theorem disallowed_sums {t u : ℝ} (ht : 0 < t) (hu : u = b*t)
    (he : u = 1+(1-delta d m)*t) (k : ℕ) :
    4*(k:ℝ)*t^2 ≠ 2 ∧
    ∀ z : ℕ, z ≤ 2 → 4*(k:ℝ)*t^2 + 2*(u-t)^2 + 4*(z:ℝ)*t*u ≠ 2 := by
  have hi : (delta d m + b - 1)*t = 1 := by linarith
  have hi' : (delta d m + b - 1)^2 * t^2 = 1 := by rw [← mul_pow,hi,one_pow]
  have h0 := pow_ne_zero 2 ht.ne'
  constructor
  · intro hd
    apply h.exclude_same k
    apply mul_right_cancel₀ h0
    linarith
  · intro z hz hd
    apply h.exclude_different k z hz
    apply mul_right_cancel₀ h0
    rw [hu] at hd
    linear_combination hd/4 - hi'/2 + t^2/2 * h.square_identity

end TriangleData
#print axioms TriangleData.disallowed_sums

end ContactProofs.PaperA
