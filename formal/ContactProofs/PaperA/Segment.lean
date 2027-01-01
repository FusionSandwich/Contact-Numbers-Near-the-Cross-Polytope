/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Statements

/-! # The common sphere and chords in the ten-point problem -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

/-- Coordinates relative to the midpoint of the segment touched by U. -/
structure SegmentSphere {d : ℕ} (U : Finset (E d)) (p : E d → E d) (n : E d) : Prop where
  normal : n ≠ 0
  diff : ∀ x y, p x - p y = x - y
  perp : ∀ x ∈ U, ⟪n,p x⟫ = 0
  self : ∀ x ∈ U, ⟪p x,p x⟫ = 3/4

namespace SegmentSphere
variable {d : ℕ} {U : Finset (E d)} {p : E d → E d} {n x y a b : E d}

theorem make (ha : ∀ x ∈ U, dist x a = 1) (hb : ∀ x ∈ U, dist x b = 1)
    (he : dist a b = 1) : ∃ p n, SegmentSphere U p n := by
  let o := (1/2 : ℝ) • (a+b)
  let p := fun x : E d => x - o
  let n := a-b
  have hn : ‖n‖^2 = 1 := by rw [show n = a-b from rfl,← dist_eq_norm,he,one_pow]
  have hs (x : E d) (hx : x ∈ U) :
      ⟪n,p x⟫ = 0 ∧ ⟪p x,p x⟫ = 3/4 := by
    have h₁ : ‖p x - (1/2 : ℝ) • n‖^2 = 1 := by
      rw [show p x - (1/2 : ℝ) • n = x-a by unfold p o n; module,
        ← dist_eq_norm,ha x hx,one_pow]
    have h₂ : ‖p x + (1/2 : ℝ) • n‖^2 = 1 := by
      rw [show p x + (1/2 : ℝ) • n = x-b by unfold p o n; module,
        ← dist_eq_norm,hb x hx,one_pow]
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,mul_pow,
      Real.norm_eq_abs,sq_abs,hn] at h₁
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,mul_pow,
      Real.norm_eq_abs,sq_abs,hn] at h₂
    rw [real_inner_comm (p x) n,real_inner_self_eq_norm_sq]
    constructor <;> linarith
  refine ⟨p,n,?_,fun x y => sub_sub_sub_cancel_right x y o,
    fun x hx => (hs x hx).1, fun x hx => (hs x hx).2⟩
  intro h
  rw [h,norm_zero] at hn
  norm_num at hn

variable (H : SegmentSphere U p n)
include H

theorem dot (hx : x ∈ U) (hy : y ∈ U) :
    ⟪p x,p y⟫ = 3/4 - dist x y ^ 2 / 2 := by
  have h := norm_sub_sq_real (p x) (p y)
  rw [H.diff,← dist_eq_norm,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    H.self _ hx,H.self _ hy] at h
  linarith

theorem contact (hx : x ∈ U) (hy : y ∈ U) (he : dist x y = 1) :
    ⟪p x,p y⟫ = 1/4 := by rw [H.dot hx hy,he]; norm_num

theorem sum_sq (hx : x ∈ U) (hy : y ∈ U) :
    ⟪p x+p y,p x+p y⟫ = 3 - dist x y ^ 2 := by
  rw [inner_add_left,inner_add_right,inner_add_right,H.self _ hx,H.self _ hy,
    real_inner_comm (p x) (p y),H.dot hx hy]
  ring

#print axioms make
end SegmentSphere
end ContactProofs.PaperA
