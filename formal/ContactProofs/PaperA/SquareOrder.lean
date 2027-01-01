/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.SquareRows
import ContactProofs.PaperA.CrossStrain

/-! # The curvature constant and conditioning of the odd-square example -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

theorem bend_zero {d : ℕ} (X : Finset (E d)) (w : E d → E d) : bend X 0 w = 4 * strain X w := by
  rw [bend, strain, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  split_ifs
  · simp only [Pi.zero_apply, sub_self, norm_zero]; ring
  · ring

theorem bend_sub_trivial {d : ℕ} (X : Finset (E d)) (u w : E d → E d) (b : E d) (W : E d →ₗ[ℝ] E d)
    (hW : ∀ x, ⟪W x, x⟫ = 0) : bend X u (fun x => w x - (b + W x)) = bend X u w := by
  refine sum_congr rfl fun a _ => ?_
  have : w a.1 - (b + W a.1) - (w a.2 - (b + W a.2)) = (w a.1 - w a.2) - W (a.1 - a.2) := by
    rw [map_sub]; abel
  simp only [this, inner_sub_right, real_inner_comm (W _), hW, sub_zero]

namespace Square

variable {t : ℕ} (ht : 2 ≤ t)
include ht

/-- A normalized form of the second-order term. -/
theorem normalize {β : Fin 4 → ℝ} {w : E (dim t) → E (dim t)} {H : ℝ}
    (hb : bend (config t) (flex t β) w ≤ 2*H) :
    ∃ (b : E (dim t)) (W : E (dim t) →ₗ[ℝ] E (dim t)), (∀ x, ⟪W x, x⟫ = 0) ∧
      bend (config t) (flex t β) (fun x => w x - (b + W x)) ≤ 2*H ∧
      4 * ∑ z ∈ cross (dim t), ‖w z - (b + W z)‖^2 ≤ H := by
  obtain ⟨b,W,hW,h1⟩ := cross_strain (by have := big ht; omega) w
  refine ⟨b,W,hW,by rwa [bend_sub_trivial _ _ _ _ _ hW],?_⟩
  have h2 : 4 * strain (cross (dim t)) w ≤ bend (config t) (flex t β) w := by
    rw [← bend_zero, bend, bend]
    refine le_trans (le_of_eq (sum_congr rfl fun a ha => ?_)) (sum_le_sum_of_subset_of_nonneg
      (offDiag_mono (subset_union_left : cross (dim t) ⊆ config t)) fun a _ _ => by split_ifs <;> positivity)
    obtain ⟨ha,ha',-⟩ := mem_offDiag.mp ha
    simp only [flex_core ht β ha, flex_core ht β ha', Pi.zero_apply]
  linarith

/-- Lower bound for the second-order residual of the four free velocities. -/
theorem curvature {β : Fin 4 → ℝ} {w : E (dim t) → E (dim t)} {e : ℝ} (he : 0 ≤ e)
    (hb : bend (config t) (flex t β) w ≤ 2*e^2) (i : Fin 4) : β i^2 ≤ 56*dim t*e := by
  have h0 : (2:ℝ) ≤ t := by exact_mod_cast ht
  obtain ⟨b,W,hW,h1,h2⟩ := normalize ht hb
  set v := fun x => w x - (b + W x) with hv
  choose D c hD hDv using addition_velocity ht h1 h2
  have hs : (5:ℝ) ≤ 2*t+1 := by linarith
  have key := four_small hs (b := β) (F := 7*e) (fun i j hij => ?_) i
  · refine key.trans (le_of_eq ?_)
    rw [dim]; push_cast; ring
  have hi : point t i ∈ config t := (mem_config _).mpr (Or.inr ⟨i,rfl⟩)
  have hj : point t j ∈ config t := (mem_config _).mpr (Or.inr ⟨j,rfl⟩)
  have h3 := (bend_star hi (T := {point t j}) (singleton_subset_iff.mpr hj)
    (fun y hy => by rw [mem_singleton.mp hy]; exact point_touch ht hij) (flex t β) v).trans h1
  rw [sum_singleton, flex_point ht, flex_point ht, ← sub_smul, norm_smul, mul_pow] at h3
  have h4 : ‖(EuclideanSpace.single (last t) 1 : E (dim t))‖ = 1 := by simp
  rw [h4, Real.norm_eq_abs, sq_abs, one_pow, mul_one] at h3
  have h5 : ‖point t i - point t j‖ = 1 := by rw [← dist_eq_norm]; exact point_touch ht hij
  have h6 := norm_sub_sq_real (point t i) (point t j)
  rw [h5, point_norm ht, point_norm ht] at h6
  have h7 : ⟪point t i - point t j, v (point t i) - v (point t j)⟫ =
      ⟪point t i - point t j, D i - D j⟫ - (2*t/(2*t+1)*β i^2 + 2*t/(2*t+1)*β j^2)/2 := by
    have e1 : v (point t i) - v (point t j) = (D i - D j) - ((2*t/(2*t+1)*β i^2) • point t i - (2*t/(2*t+1)*β j^2) • point t j)
        + (c i - c j) • EuclideanSpace.single (last t) 1 := by
      rw [show v (point t i) = _ from hDv i, show v (point t j) = _ from hDv j, sub_smul]; abel
    rw [e1, inner_add_right, inner_sub_right _ (D i - D j)]
    have e2 : ⟪point t i - point t j, (c i - c j) • EuclideanSpace.single (last t) (1:ℝ)⟫ = 0 := by
      rw [inner_sub_left, point_last_inner, point_last_inner, sub_zero]
    have e3 : ⟪point t i - point t j, point t i⟫ = 1/2 := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, point_norm ht, real_inner_comm]; linarith
    have e4 : ⟪point t i - point t j, point t j⟫ = -(1/2) := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, point_norm ht]; linarith
    rw [e2, add_zero, inner_sub_right (point t i - point t j) (_ • _), inner_smul_right, inner_smul_right, e3, e4]
    ring
  rw [h7] at h3
  set Q := ⟪point t i - point t j, D i - D j⟫ with hQ
  have hn : ∀ i, ‖D i‖ ≤ 142/100*e := fun i => by
    refine le_of_sq_le_sq ?_ (by positivity)
    have := hD i
    nlinarith [sq_nonneg e]
  have h8 : |Q| ≤ 284/100*e := by
    have a1 := abs_real_inner_le_norm (point t i - point t j) (D i - D j)
    rw [h5, one_mul] at a1
    have a2 := norm_sub_le (D i) (D j)
    linarith [hn i, hn j]
  have h9 : |(β i - β j)^2 + 2*(Q - (2*t/(2*t+1)*β i^2 + 2*t/(2*t+1)*β j^2)/2)| ≤ e := by
    refine abs_le_of_sq_le_sq ?_ he
    linarith
  have h10 : (β i^2 + β j^2)/(2*t+1) - 2*β i*β j =
      ((β i - β j)^2 + 2*(Q - (2*t/(2*t+1)*β i^2 + 2*t/(2*t+1)*β j^2)/2)) - 2*Q := by
    field_simp; ring
  rw [h10]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_two]
  linarith

/-- First-order residuals bound the distance to the infinitesimal motions. -/
theorem conditioned_field (w : E (dim t) → E (dim t)) {H : ℝ} (hb : strain (config t) w ≤ H) :
    ∃ v : E (dim t) → E (dim t), Motion (config t) v ∧ ∑ x ∈ config t, ‖w x - v x‖^2 ≤ 17*H := by
  have h0 : flex t (fun _ => 0) = 0 := by ext x; simp [flex]
  have h1 : bend (config t) (flex t fun _ => 0) w ≤ 2*(2*H) := by rw [h0, bend_zero]; linarith
  obtain ⟨b,W,hW,h2,h3⟩ := normalize ht h1
  choose D c hD hDv using addition_velocity ht h2 h3
  refine ⟨fun x => flex t c x + (b + W x),?_,?_⟩
  · intro x hx y hy hxy
    have e1 : flex t c x + (b + W x) - (flex t c y + (b + W y)) = (flex t c x - flex t c y) + W (x-y) := by
      rw [map_sub]; abel
    rw [e1, inner_add_right, flex_motion ht c x hx y hy hxy, real_inner_comm, hW, add_zero]
  · rw [config, sum_union (by
      rw [disjoint_left]; intro x h4 h5
      obtain ⟨i,_,rfl⟩ := mem_image.mp h5
      exact point_not_core ht i h4), sum_image fun a _ b _ h => point_injective ht h]
    have h4 : ∑ x ∈ cross (dim t), ‖w x - (flex t c x + (b + W x))‖^2 = ∑ x ∈ cross (dim t), ‖w x - (b + W x)‖^2 :=
      sum_congr rfl fun x hx => by rw [flex_core ht c hx, zero_add]
    have h5 : ∑ i, ‖w (point t i) - (flex t c (point t i) + (b + W (point t i)))‖^2 ≤ ∑ _i : Fin 4, 2*(2*H) := by
      refine sum_le_sum fun i _ => ?_
      have e1 : w (point t i) - (flex t c (point t i) + (b + W (point t i))) = D i := by
        have := hDv i
        simp only [zero_pow two_ne_zero, mul_zero, zero_smul, sub_zero] at this
        rw [flex_point ht, sub_add_eq_sub_sub_swap, this]; abel
      rw [e1]; exact hD i
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
    push_cast at h5
    beta_reduce
    rw [h4]
    linarith [(strain_nonneg (config t) w).trans hb]

#print axioms curvature
#print axioms conditioned_field

end Square
end ContactProofs.PaperA
