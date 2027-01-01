/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Threshold

/-! # Solving the different-position construction equations -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d k : ℕ}

/-- We solve directly for scaled height t and free coordinate u.
The auxiliary D is R−b in the paper, where b=u/t. -/
structure MissParameters (d k : ℕ) (t u : ℝ) : Prop where
  pos : 0 < t
  interior : |u| < t
  norm : ((d:ℝ)-1)*t^2 + u^2 = 1+2*t
  touch : 4*(2*(k:ℝ))*t^2 + 2*(u-t)^2 = 2

theorem solve_marks (hd : 2 ≤ d)
    (hl : threshold d - 2 < 2*(k:ℝ)) (hu : 2*(k:ℝ) < threshold d) :
    ∃ t u : ℝ, MissParameters d k t u := by
  let D := (d:ℝ)/2-2*k
  let L := (d:ℝ)-1+(1-D)^2
  have hr := root_gt_one (show 1 ≤ d by omega)
  have hLo : capRoot d - 1 < D := by unfold D; linarith [threshold_eq d]
  have hHi : D < capRoot d + 1 := by unfold D; linarith [threshold_eq d]
  have hp : 0 < D := by linarith
  have hL : 0 < L := by
    unfold L
    have hh : (2:ℝ) ≤ d := by exact_mod_cast hd
    linarith [sq_nonneg (1-D)]
  let t := 2*D/L
  let u := 1+(1-D)*t
  have ht : 0 < t := by unfold t; positivity
  have htL : t*L = 2*D := div_mul_cancel₀ _ hL.ne'
  have huL : u*L = (d:ℝ)-D^2 := by
    unfold u
    rw [add_mul,one_mul,mul_assoc,htL]
    unfold L
    ring
  have hi : (d:ℝ)-D^2 < 2*D := by
    have h := mul_pos (show 0 < D+1-capRoot d by linarith)
      (show 0 < D+1+capRoot d by linarith)
    nlinarith [root_sq d]
  have lo : -(2*D) < (d:ℝ)-D^2 := by
    have h := mul_pos (show 0 < capRoot d-(D-1) by linarith)
      (show 0 < capRoot d+(D-1) by linarith)
    nlinarith [root_sq d]
  refine ⟨t,u,ht,abs_lt.mpr ⟨?_,?_⟩,?_,?_⟩
  · by_contra! h
    have hh := mul_le_mul_of_nonneg_right h hL.le
    rw [neg_mul,htL,huL] at hh
    linarith
  · by_contra! h
    have hh := mul_le_mul_of_nonneg_right h hL.le
    rw [htL,huL] at hh
    linarith
  · unfold L at htL
    unfold u
    linear_combination t * htL
  · unfold L at htL
    unfold u
    have he : 2*D = (d:ℝ)-4*k := by unfold D; ring
    linear_combination 2*t * htL + 2*t^2 * he

#print axioms solve_marks

end ContactProofs.PaperA
