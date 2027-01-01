/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.SquareCurvature

/-! # Rows of the odd-square example -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA.Square

variable {t : ℕ}

/-- The pole on axis `k` that touches the addition `i`. -/
def pole (t : ℕ) (i : Fin 4) (k : Fin (dim t)) : E (dim t) := vertex (k,decide (k ∉ mask t i))

theorem pole_mem (i : Fin 4) (k : Fin (dim t)) : pole t i k ∈ cross (dim t) := mem_image_of_mem _ (mem_univ _)

theorem pole_injective (i : Fin 4) : Function.Injective (pole t i) := fun a b h =>
  (Prod.mk.inj (vertex_injective _ h)).1

theorem pole_inner (i : Fin 4) (k : Fin (dim t)) (u : E (dim t)) :
    ⟪pole t i k, u⟫ = (if k ∈ mask t i then (-1:ℝ) else 1) * u k / Real.sqrt 2 := by
  have h : ⟪axis k, u⟫ = u k / Real.sqrt 2 := by
    rw [real_inner_comm, axis, EuclideanSpace.inner_single_right]; simp [div_eq_mul_inv, mul_comm]
  by_cases hk : k ∈ mask t i <;> simp [pole, vertex, hk, h] <;> ring

variable (ht : 2 ≤ t)
include ht

theorem point_coord (i : Fin 4) (k : Fin (dim t)) :
    point t i k = if k = last t then 0 else 1/(2*t) * (if k ∈ mask t i then (-1:ℝ) else 1) / Real.sqrt 2 := by
  rw [point, site_apply, word]
  split_ifs <;> ring

theorem pole_touch (i : Fin 4) {k : Fin (dim t)} (hk : k ≠ last t) : dist (point t i) (pole t i k) = 1 := by
  have h0 : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  by_cases h : k ∈ mask t i
  · have : pole t i k = -axis k := by simp [pole, vertex, h]
    rw [this, point, site_negative_contact, word_height ht, word, if_neg hk, if_pos h]
  · have : pole t i k = axis k := by simp [pole, vertex, h]
    rw [this, point, site_positive_contact, word_height ht, word, if_neg hk, if_neg h]

theorem point_inner (i : Fin 4) (u : E (dim t)) :
    ⟪point t i, u⟫ = 1/(2*t) * ∑ k ∈ univ.erase (last t), ⟪pole t i k, u⟫ := by
  rw [real_inner_comm, PiLp.inner_apply, ← add_sum_erase univ _ (mem_univ (last t)), point_last]
  simp only [RCLike.inner_apply, conj_trivial, zero_mul, zero_add]
  rw [mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [point_coord ht, if_neg (ne_of_mem_erase hk), pole_inner]; ring

theorem point_norm (i : Fin 4) : ‖point t i‖^2 = (t+1)/(2*t) := by
  have h0 : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have h := word_height ht i
  have h2 : ‖point t i‖^2 = (∑ k, word (1/(2*(t:ℝ))) (last t) (mask t i) k^2)/2 := by
    rw [point, EuclideanSpace.norm_sq_eq, sum_div]
    refine sum_congr rfl fun k _ => ?_
    rw [site_apply, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (by norm_num)]
  rw [height] at h
  rw [h2]
  field_simp at h ⊢
  linarith

/-- The pole rows at an addition control the ordinary part of its velocity. -/
theorem point_rows (i : Fin 4) {D : E (dim t)} (hD : D (last t) = 0) :
    ‖D‖^2 ≤ 2 * ∑ k ∈ univ.erase (last t), ⟪point t i - pole t i k, D⟫^2 := by
  have h0 : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have h1 : ‖D‖^2 = 2 * ∑ k ∈ univ.erase (last t), ⟪pole t i k, D⟫^2 := by
    rw [EuclideanSpace.norm_sq_eq, ← add_sum_erase univ _ (mem_univ (last t)), hD, norm_zero, mul_sum]
    rw [zero_pow two_ne_zero, zero_add]
    refine sum_congr rfl fun k _ => ?_
    rw [pole_inner, div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.norm_eq_abs, sq_abs]
    split_ifs <;> ring
  have hc : ((univ.erase (last t)).card:ℝ) = 4*t^2+4*t := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, dim_eq]; push_cast; ring
  set S := ∑ k ∈ univ.erase (last t), ⟪pole t i k, D⟫ with hS
  have h2 : ∑ k ∈ univ.erase (last t), ⟪point t i - pole t i k, D⟫^2 =
      S^2 + ∑ k ∈ univ.erase (last t), ⟪pole t i k, D⟫^2 := by
    have : ∀ k, ⟪point t i - pole t i k, D⟫^2 = (1/(2*t)*S)^2 - 2*(1/(2*t)*S)*⟪pole t i k, D⟫ +
        ⟪pole t i k, D⟫^2 := fun k => by rw [inner_sub_left, point_inner ht]; ring
    rw [sum_congr rfl fun k _ => this k, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, hc,
      ← mul_sum, ← hS]
    congr 1
    field_simp
    ring
  rw [h1, h2]
  nlinarith [sq_nonneg S]

omit ht in
theorem pole_last (i : Fin 4) {k : Fin (dim t)} (hk : k ≠ last t) (c : ℝ) :
    ⟪pole t i k, c • EuclideanSpace.single (last t) (1:ℝ)⟫ = 0 := by
  rw [pole_inner]; simp [hk]

omit ht in
theorem point_last_inner (i : Fin 4) (c : ℝ) : ⟪point t i, c • EuclideanSpace.single (last t) (1:ℝ)⟫ = 0 := by
  rw [inner_smul_right, EuclideanSpace.inner_single_right, point_last]; simp

/-- Velocities at an addition: a multiple of the point, a free part, and a small remainder. -/
theorem addition_velocity {β : Fin 4 → ℝ} {w : E (dim t) → E (dim t)} {H : ℝ}
    (hb : bend (config t) (flex t β) w ≤ 2*H) (hp : 4 * ∑ z ∈ cross (dim t), ‖w z‖^2 ≤ H) (i : Fin 4) :
    ∃ (D : E (dim t)) (c : ℝ), ‖D‖^2 ≤ 2*H ∧
      w (point t i) = D - (2*t/(2*t+1)*β i^2) • point t i + c • EuclideanSpace.single (last t) 1 := by
  have h0 : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hi : point t i ∈ config t := (mem_config _).mpr (Or.inr ⟨i,rfl⟩)
  set g : ℝ := 2*t/(2*t+1)*β i^2 with hg
  let V := w (point t i) + g • point t i
  let e : E (dim t) := EuclideanSpace.single (last t) 1
  refine ⟨V - V (last t) • e,V (last t),?_,by simp only [V, e]; abel⟩
  refine (point_rows ht i (by simp [e])).trans ?_
  have hrow : ∀ k ∈ univ.erase (last t), ⟪point t i - pole t i k, V - V (last t) • e⟫ =
      1/2*(‖flex t β (point t i) - flex t β (pole t i k)‖^2 + 2*⟪point t i - pole t i k, w (point t i) - w (pole t i k)⟫) +
        ⟪point t i - pole t i k, w (pole t i k)⟫ := by
    intro k hk
    have hk := ne_of_mem_erase hk
    have h1 := pole_touch ht i hk
    rw [dist_eq_norm] at h1
    have h2 : ⟪point t i - pole t i k, point t i⟫ = (2*t+1)/(4*t) := by
      have h3 : ‖pole t i k‖^2 = 1/2 := by
        have h4 : ‖axis k‖^2 = 1/2 := by
          rw [← real_inner_self_eq_norm_sq, axis, EuclideanSpace.inner_single_right]
          simp only [PiLp.single_apply, if_true, conj_trivial]
          rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num
        rw [pole, vertex]
        split_ifs
        · exact h4
        · rw [norm_neg]; exact h4
      have h4 := norm_sub_sq_real (point t i) (pole t i k)
      rw [h1, h3, point_norm ht] at h4
      rw [inner_sub_left, real_inner_self_eq_norm_sq, point_norm ht, real_inner_comm]
      field_simp at h4 ⊢
      linarith
    have h5 : ⟪point t i - pole t i k, V (last t) • e⟫ = 0 := by
      rw [inner_sub_left, point_last_inner, pole_last i hk, sub_zero]
    have h6 : ‖flex t β (point t i) - flex t β (pole t i k)‖^2 = β i^2 := by
      rw [flex_core ht β (pole_mem i k), flex_point ht, sub_zero, norm_smul, mul_pow]
      simp
    rw [inner_sub_right _ V, h5, sub_zero, h6]
    simp only [V]
    rw [inner_add_right, inner_smul_right, h2, inner_sub_right, hg]
    field_simp
    ring
  rw [sum_congr rfl fun k hk => by rw [hrow k hk]]
  have hstar := (bend_star hi (T := (univ.erase (last t)).image (pole t i))
    (fun y hy => by
      obtain ⟨k,_,rfl⟩ := mem_image.mp hy
      exact mem_union_left _ (pole_mem i k)) (fun y hy => by
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
      exact pole_touch ht i (ne_of_mem_erase hk)) (flex t β) w).trans hb
  rw [sum_image fun a _ b _ h => pole_injective i h] at hstar
  have hpoles : ∑ k ∈ univ.erase (last t), ⟪point t i - pole t i k, w (pole t i k)⟫^2 ≤
      ∑ z ∈ cross (dim t), ‖w z‖^2 := by
    have h1 : ∑ k ∈ univ.erase (last t), ⟪point t i - pole t i k, w (pole t i k)⟫^2 ≤
        ∑ k ∈ univ.erase (last t), ‖w (pole t i k)‖^2 := by
      refine sum_le_sum fun k hk => ?_
      have h4 := abs_real_inner_le_norm (point t i - pole t i k) (w (pole t i k))
      rw [← dist_eq_norm, pole_touch ht i (ne_of_mem_erase hk), one_mul] at h4
      exact sq_le_sq' (by linarith [(abs_le.mp h4).1]) (abs_le.mp h4).2
    refine h1.trans ?_
    rw [← sum_image (f := fun z => ‖w z‖^2) fun a _ b _ h => pole_injective i h]
    refine sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun _ _ _ => sq_nonneg _
    obtain ⟨k,_,rfl⟩ := mem_image.mp hy
    exact pole_mem i k
  have hsplit : ∀ x y : ℝ, (1/2*x + y)^2 ≤ 1/2*x^2 + 2*y^2 := fun x y => by nlinarith [sq_nonneg (1/2*x - y)]
  have h7 := sum_le_sum fun (k : Fin (dim t)) (_ : k ∈ univ.erase (last t)) => hsplit
    (‖flex t β (point t i) - flex t β (pole t i k)‖^2 + 2*⟪point t i - pole t i k, w (point t i) - w (pole t i k)⟫)
    ⟪point t i - pole t i k, w (pole t i k)⟫
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h7
  linarith

#print axioms addition_velocity

end ContactProofs.PaperA.Square
