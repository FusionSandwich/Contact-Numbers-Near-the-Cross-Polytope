/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Statements

/-! # Constants for the two degree cutoffs and the fourth moment -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

/-- At the proposed crossing R=5√L/2 the two bounds on the mean
square row sum u² are incompatible. The upper inequality has already
been multiplied by 13√L. -/
theorem crossing_impossible {r u : ℝ} (hr : 3 ≤ r^2) (hp : 0 ≤ r)
    (hlo : (5/2*r)*(5/2*r-1) ≤ 2*u)
    (hhi : 13*r*(99/100)*u ≤ 13*r*r^2 + (3+5*r)*u + 3) : False := by
  have h : 173/100 ≤ r := by nlinarith
  have hu : 12/5*r^2 ≤ u := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h) hp]
  have ht : 0 ≤ (13*r*(99/100) - (3+5*r)) * (u - 12/5*r^2) :=
    mul_nonneg (by linarith) (by linarith)
  have h3 := mul_le_mul_of_nonneg_right h (sq_nonneg r)
  linarith only [ht,hhi,h3,hr]

/-- The strict bound by 174 L² in (many-four). -/
theorem fourth_constant {r q : ℝ} (hr : 3 ≤ r^2) (hp : 0 ≤ r) (hq : q ≤ 13*r^3) :
    (5/2*r+1)*(2*q+8+(5/2*r)^3)+(5/2*r)^4 < 174*(r^2)^2 := by
  have h : 173/100 ≤ r := by nlinarith
  have ht := mul_le_mul_of_nonneg_left hq (show 0 ≤ 5/2*r+1 by positivity)
  have h₁ := mul_le_mul_of_nonneg_right h hp
  have h₂ := mul_le_mul_of_nonneg_right h (sq_nonneg r)
  have h₃ := mul_le_mul_of_nonneg_right h (show 0 ≤ r^3 by positivity)
  linarith only [ht,hr,h₁,h₂,h₃]

theorem trimmed_fraction {n r q : ℝ} (hr : 3 ≤ r^2) (hp : 0 ≤ r)
    (hn : 1800*(r^2)^2 ≤ n) (hq : q ≤ 13*r^3) : 99/100*n ≤ n-q := by
  have h : 1 ≤ r := by nlinarith
  have ht := mul_le_mul_of_nonneg_right h (show 0 ≤ r^3 by positivity)
  linarith only [hn,hq,ht,show 0 ≤ r^3 by positivity]

theorem low_cutoff {n r : ℝ} (hr : 3 ≤ r^2) (hp : 0 ≤ r)
    (hn : 1800*(r^2)^2 ≤ n) : 15*r^2 * (13*r) ≤ n := by
  have h : 1 ≤ r := by nlinarith
  have ht := mul_le_mul_of_nonneg_right h (show 0 ≤ r^3 by positivity)
  linarith only [hn,ht,show 0 ≤ r^3 by positivity]

/-- The neighbourhood of a star on W fits into the local budget. -/
theorem star_budget {L d : ℕ} (hL : 3 ≤ L) (hd : 900*L^2 ≤ d) :
    (15*L+1)^2 + 2 ≤ d := by nlinarith

/-- The corresponding calculation for the union of adjacent blocks. -/
theorem block_star_budget {L d : ℕ} (hL : 3 ≤ L) (hd : 900*L^2 ≤ d) :
    (4*(15*L)-2)*(15*L-1)+2+2 ≤ d := by
  have h : 4*(15*L)-2+2 = 4*(15*L) := by omega
  have h' : 15*L-1+1 = 15*L := by omega
  generalize 4*(15*L)-2 = a at h ⊢
  generalize 15*L-1 = b at h' ⊢
  have he := congrArg (fun k => k * (b+1)) h
  have hh := congrArg (fun k => 4*(15*L)*k) h'
  nlinarith only [he,hh,h,h',hd,hL]

/-- The terminal contradiction in the disjoint-pairs argument. -/
theorem matching_impossible {n L b s k : ℕ} (hL : 3 ≤ L) (hn : 1800*L^2 ≤ n)
    (he : n = b+s+2*k) (hb : 15*b ≤ n)
    (hs : s < 348*L^2 + 3*(2*b+8)) (hk : 4*k ≤ 5*(2*b+8)) : False := by
  have : 9 ≤ L^2 := by nlinarith
  omega

#print axioms crossing_impossible
#print axioms fourth_constant
#print axioms matching_impossible

end ContactProofs.PaperA
