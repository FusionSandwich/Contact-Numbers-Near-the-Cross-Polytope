/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Next.Labelling

/-! # NEXT §2. Integer witnesses to a forbidden bordered minor -/

open Finset Classical
noncomputable section
namespace ContactProofs.Next
open Test

variable {n d : ℕ} {p : Fin n → E d} {V Y : Vertices n}

private theorem known_entry (h : Layout p) {x j : Fin n}
    (he : paint p x j = 0 ∨ paint p x j = 2) :
    (entry (paint p) x j : ℝ) = 1 - dist (p x) (p j) ^ 2 := by
  by_cases hne : x = j
  · subst j
    simp [entry]
  rcases he with he | he
  · simp [entry,hne,he,h.touch.mp ⟨hne,he⟩]
  · simp [entry,hne,he,(painted_two p x j).mp he]
    <;> norm_num

/-- Integer combinations of equal total mass annihilate every constant
potential, using just the columns on which the weights are known. -/
private theorem annihilate (h : Layout p) {f : Fin n → ℝ} {c : ℝ}
    (hr : ∀ x ∈ V, ∑ j ∈ Y, (1 - dist (p x) (p j) ^ 2) * f j = c)
    {u v : Mult d n} (hz : ∑ x ∈ V, diff u v x = 0)
    (hk : ∀ x ∈ V, diff u v x ≠ 0 → ∀ j ∈ Y, paint p x j = 0 ∨ paint p x j = 2) :
    ∑ j ∈ Y, (comb (paint p) V u v j : ℝ) * f j = 0 := by
  calc
    _ = ∑ x ∈ V, ∑ j ∈ Y, (diff u v x : ℝ) * ((1 - dist (p x) (p j) ^ 2) * f j) := by
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      rw [comb,Int.cast_sum,sum_mul]
      apply sum_congr rfl
      intro x hx
      by_cases he : diff u v x = 0
      · simp [he]
      rw [Int.cast_mul,known_entry h (hk x hx he j hj),mul_assoc]
    _ = ∑ x ∈ V, (diff u v x : ℝ) * c := by
      apply sum_congr rfl
      intro x hx
      rw [← mul_sum, hr x hx]
    _ = 0 := by rw [← sum_mul,← Int.cast_sum,hz,Int.cast_zero,zero_mul]

/-- An isolated column has coefficient zero in every affine dependence. -/
private theorem kills {f a : Fin n → ℝ} {i k : Fin n}
    (hz : ∑ j ∈ Y, f j = 0) (he : ∑ j ∈ Y, a j * f j = 0)
    (hi : i ∈ Y) (hne : a i ≠ a k) (hc : ∀ j ∈ Y, j ≠ i → a j = a k) : f i = 0 := by
  have he' : (∑ j ∈ Y, (a j - a k) * f j) = 0 := by
    simp_rw [sub_mul]
    rw [sum_sub_distrib,he,← mul_sum,hz,mul_zero,sub_zero]
  rw [sum_eq_single_of_mem i hi] at he'
  · exact (mul_eq_zero.mp he').resolve_left (sub_ne_zero.mpr hne)
  · intro j hj hj'
    rw [hc j hj hj',sub_self,zero_mul]

theorem Layout.rankAt (h : Layout p) (V : Vertices n) : Test.rankAt (paint p) V d := by
  intro Y hy hn
  have hsub := image_mono (f := p) hy
  obtain ⟨f,c,dep,_⟩ := affine_rows hsub (by rw [h.size,hn])
  obtain ⟨x,hx,hne⟩ := dep.nonzero
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (dep.lives x hx hne)
  have hz : ∑ j ∈ Y, f (p j) = 0 := by
    rw [← sum_image h.inj.injOn]
    exact (sum_subset hsub fun z hZ hz =>
      Classical.byContradiction fun hne' => hz (dep.lives _ hZ hne')).trans dep.total
  have hr (z : Fin n) (hZ : z ∈ V) :
      ∑ j ∈ Y, (1 - dist (p z) (p j) ^ 2) * f (p j) = c := by
    have he := (dep.lives.restrict hsub (p z)).trans (dep.rows _ (mem_image_of_mem _ hZ))
    rw [row,sum_image h.inj.injOn] at he
    exact he
  refine ⟨i,hi,?_⟩
  rintro ⟨u,v,hu,hk,k,_,hneq,hc⟩
  exact hne (kills (f := fun j => f (p j)) (a := fun j => (comb (paint p) V u v j : ℝ))
    (k := k) hz (annihilate h hr hu hk) hi (by exact_mod_cast hneq)
    (fun j hj hji => congrArg (fun z : ℤ => (z : ℝ)) (hc j hj hji)))

#print axioms Layout.rankAt
end ContactProofs.Next
