/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Counting
import ContactProofs.PaperA.Scaled

/-! # The vertices and contact counts of the regular cross-polytope -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ}

theorem axis_pair (i j : Fin d) :
    ⟪axis i, axis j⟫ = if j = i then (1 : ℝ) / 2 else 0 := by
  rw [axis_inner, axis_apply]
  split
  · rw [← sq, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  · rw [mul_zero]

/-- The only missing edge at a vertex is the opposite vertex. -/
theorem vertex_distance (i j : Fin d) (b c : Bool) :
    dist (vertex (i,b)) (vertex (j,c)) ^ 2 =
      if j = i then (if b = c then 0 else 2) else 1 := by
  rw [dist_eq_norm, norm_sub_sq_real]
  by_cases h : j = i <;> cases b <;> cases c <;>
    norm_num [vertex, norm_neg, inner_neg_left, inner_neg_right, axis_norm, axis_pair, h]

theorem vertex_sep (a b : Fin d × Bool) (hne : a ≠ b) :
    1 ≤ dist (vertex a) (vertex b) := by
  obtain ⟨i,s⟩ := a
  obtain ⟨j,t⟩ := b
  rw [sep_sq, vertex_distance]
  by_cases h : j = i
  · subst j
    have hh : s ≠ t := fun he => hne (by rw [he])
    norm_num [hh]
  · simp [h]

theorem vertex_injective (d : ℕ) : Function.Injective (vertex (d := d)) :=
  (image_packing vertex_sep).1

theorem cross_separated (d : ℕ) : Separated (cross d) :=
  (image_packing vertex_sep).2

@[simp] theorem cross_card (d : ℕ) : (cross d).card = 2 * d := by
  rw [cross, card_image_of_injective _ (vertex_injective d)]
  simp [Nat.mul_comm]

/-- Split the contacts with the core into one summand per axis. -/
theorem degree_cross (x : E d) :
    degree (cross d) x = ∑ i : Fin d,
      ((if dist x (axis i) = 1 then 1 else 0) +
       (if dist x (-axis i) = 1 then 1 else 0)) := by
  rw [degree_sum, cross, sum_image (vertex_injective d).injOn, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  rfl

theorem vertex_contact (i j : Fin d) (b c : Bool) :
    dist (vertex (i,b)) (vertex (j,c)) = 1 ↔ j ≠ i := by
  rw [contact_sq, vertex_distance]
  by_cases h : j = i <;> by_cases he : b = c <;> norm_num [h, he]

theorem vertex_degree (a : Fin d × Bool) : degree (cross d) (vertex a) = 2 * (d - 1) := by
  obtain ⟨i,b⟩ := a
  rw [degree_sum, cross, sum_image (vertex_injective d).injOn, Fintype.sum_prod_type]
  calc
    _ = ∑ j : Fin d, if j ≠ i then (2 : ℕ) else 0 := by
      apply sum_congr rfl
      intro j _
      rw [Fintype.sum_bool]
      by_cases h : j = i <;> simp [vertex_contact, h]
    _ = 2 * (d - 1) := by
      rw [← sum_filter]
      have he : univ.filter (fun j => j ≠ i) = univ.erase i := by ext; simp
      rw [he, sum_const, card_erase_of_mem (mem_univ i)]
      simp [Nat.mul_comm]

/-- The core contributes `2d(d-1)` contacts. -/
theorem cross_contacts (d : ℕ) : contacts (cross d) = 2 * d * (d - 1) := by
  have h : ∀ x ∈ cross d, degree (cross d) x = 2 * (d - 1) := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    exact vertex_degree a
  rw [contacts_sum, sum_congr rfl h, sum_const, cross_card, smul_eq_mul]
  rw [show 2 * d * (2 * (d - 1)) = 2 * (2 * d * (d - 1)) by ring]
  omega

#print axioms cross_separated
#print axioms cross_card
#print axioms cross_contacts

end ContactProofs.PaperA
