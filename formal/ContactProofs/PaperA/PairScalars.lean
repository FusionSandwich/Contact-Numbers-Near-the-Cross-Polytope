/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Statements

/-! # The two directions of a matched edge in Corollary `cor:j` -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

/-- The entries of the positive inverse square root of the shifted block. -/
def pairDiag (w : ℝ) := ((Real.sqrt (1-w))⁻¹ + (Real.sqrt (1+w))⁻¹)/2
def pairOff (w : ℝ) := ((Real.sqrt (1-w))⁻¹ - (Real.sqrt (1+w))⁻¹)/2

variable {w : ℝ}

theorem pair_coeff_nonneg (hw : 0 ≤ w) (hu : w < 1) :
    0 ≤ pairDiag w ∧ 0 ≤ pairOff w := by
  constructor
  · unfold pairDiag
    positivity
  · apply div_nonneg _ (by norm_num)
    apply sub_nonneg.mpr
    rw [← one_div,← one_div (Real.sqrt (1-w))]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith))
      (Real.sqrt_le_sqrt (by linarith))

theorem pair_squares (hw : 0 ≤ w) (hu : w < 1) :
    (1-w)*(pairDiag w+pairOff w)^2 = 1 ∧
    (1+w)*(pairDiag w-pairOff w)^2 = 1 := by
  have h (t : ℝ) (ht : 0 < t) : t*((Real.sqrt t)⁻¹)^2 = 1 := by
    rw [inv_pow,Real.sq_sqrt ht.le,mul_inv_cancel₀ ht.ne']
  rw [show pairDiag w+pairOff w = (Real.sqrt (1-w))⁻¹ by unfold pairDiag pairOff; ring,
      show pairDiag w-pairOff w = (Real.sqrt (1+w))⁻¹ by unfold pairDiag pairOff; ring]
  exact ⟨h _ (by linarith),h _ (by linarith)⟩

/-- The first row of C (I−A₀) C on a vector with coordinates x,y. -/
theorem pair_inverse (hw : 0 ≤ w) (hu : w < 1) (x y : ℝ) :
    let a := pairDiag w
    let b := pairOff w
    a*(a*x+b*y-w*(a*y+b*x)) + b*(a*y+b*x-w*(a*x+b*y)) = x := by
  obtain ⟨h,k⟩ := pair_squares hw hu
  try dsimp only
  linear_combination (x+y)/2*h + (x-y)/2*k

/-- Compare the two directions before adding the row contributions. -/
theorem pair_compare (hw : 0 ≤ w) (hu : w < 1) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let a := pairDiag w
    let b := pairOff w
    (1+w)*((a*x+b*y)-(a*y+b*x))^2 ≤ (1-w)*((a*x+b*y)+(a*y+b*x))^2 := by
  obtain ⟨h,k⟩ := pair_squares hw hu
  try dsimp only
  calc
    _ = (x-y)^2 := by linear_combination (x-y)^2*k
    _ ≤ (x+y)^2 := by nlinarith [mul_nonneg hx hy]
    _ = _ := by linear_combination -(x+y)^2*h

#print axioms pair_inverse
#print axioms pair_compare

end ContactProofs.PaperA
