/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.HybridParameters
import ContactProofs.PaperA.HybridWindow

/-! # The common parameters of two one-axis misses facing one cap -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d m : ℕ} {b : ℝ}

/-- In (many-delta) b is the free coordinate divided by the height.
The equation below is 2 b Δ = d − Δ². -/
structure TriangleData (d m : ℕ) (b : ℝ) : Prop where
  large : 8 ≤ d
  low : (m : ℝ) < threshold d
  high : threshold d < (m : ℝ)+1
  relation : 2*b*delta d m = (d : ℝ) - delta d m ^ 2

theorem triangle_parameters (hd : 8 ≤ d) (ho : ¬ Values.OddSquare d)
    (hm : m = ⌊threshold d⌋₊) :
    TriangleData d m (hybridU d m / hybridT d m) := by
  have hd2 : 2 ≤ d := by omega
  have hw := (threshold_floor (show 5 ≤ d by omega) ho).2.2
  rw [← hm] at hw
  have ht := (hybrid_interior hd2 hw).1
  refine ⟨hd,hw.2,by linarith,?_⟩
  rw [← u_mul_den hd2]
  have he := t_mul_den hd2 m
  field_simp
  <;> linear_combination -hybridU d m * he

namespace TriangleData
variable (h : TriangleData d m b)
include h

theorem root_large : 3 ≤ capRoot d := by
  have hd : (8:ℝ) ≤ d := by exact_mod_cast h.large
  have hp := root_gt_one (show 1 ≤ d by have := h.large; omega)
  nlinarith [root_sq d]

theorem window : capRoot d - 1 < delta d m ∧ delta d m < capRoot d + 1 :=
  (delta_window d m).mpr ⟨by linarith [h.high],h.low⟩

theorem delta_pos : 0 < delta d m := by linarith [h.root_large,h.window.1]

theorem fraction_one : 0 < threshold d - m + b ∧ threshold d - m + b < 1 := by
  have hd := h.delta_pos
  have he : 2 * (threshold d - m + b) * delta d m =
      (1-capRoot d)*delta d m + d := by
    have hrel := h.relation
    rw [threshold_eq]
    unfold delta at hrel ⊢
    linear_combination hrel
  have hl := mul_lt_mul_of_pos_left h.window.2 (show 0 < capRoot d - 1 by linarith [h.root_large])
  have hu := mul_lt_mul_of_pos_right h.window.1 (show 0 < capRoot d + 1 by linarith [h.root_large])
  constructor
  · by_contra! hn
    have hh := mul_nonpos_of_nonpos_of_nonneg hn hd.le
    linarith [root_sq d]
  · by_contra! hn
    have hh := mul_le_mul_of_nonneg_right hn hd.le
    linarith [root_sq d]

/-- Relating the equal-position and different-position equations. -/
theorem square_identity :
    (delta d m + b - 1)^2 = 2*(2*(m:ℝ)-threshold d) + (1-b)^2 := by
  have he := h.relation
  rw [threshold_eq]
  unfold delta at he ⊢
  linear_combination he

theorem frac_half (hr : ¬ Irrational (capRoot d)) : threshold d - m = 1/2 := by
  have hs : IsSquare (d+1) := by
    by_contra hn
    apply hr
    unfold capRoot
    rw [← Nat.cast_add_one]
    exact irrational_sqrt_natCast_iff.mpr hn
  obtain ⟨r,hr'⟩ := hs
  have he : capRoot d = (r : ℝ) := by
    unfold capRoot
    rw [← Nat.cast_add_one,hr',Nat.cast_mul,← sq,Real.sqrt_sq (by positivity)]
  have ht := threshold_eq d
  rw [he] at ht
  have hl : 2*m+2*r < d+2 := by
    have : 2*(m : ℝ)+2*r < d+2 := by linarith [h.low]
    exact_mod_cast this
  have hu : d+2 < 2*m+2*r+2 := by
    have : (d : ℝ)+2 < 2*m+2*r+2 := by linarith [h.high]
    exact_mod_cast this
  have hh : (d : ℝ)+2 = 2*m+2*r+1 := by exact_mod_cast (show d+2 = 2*m+2*r+1 by omega)
  linarith

theorem signed_small (hr : ¬ Irrational (capRoot d)) : -(1/4) < b ∧ b < 0 := by
  have hh : delta d m = capRoot d := by
    unfold delta
    linarith [h.frac_half hr,threshold_eq d]
  have he := h.relation
  rw [hh,root_sq] at he
  constructor <;> nlinarith [h.root_large]

end TriangleData
#print axioms triangle_parameters
#print axioms TriangleData.frac_half
#print axioms TriangleData.square_identity

end ContactProofs.PaperA
