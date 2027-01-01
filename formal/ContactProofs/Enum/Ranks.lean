/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.Pairs
import ContactProofs.Next.FiveCases

/-! # Reading distances from certificates, and the rank condition -/

open Finset
namespace ContactProofs.Enum
open Next Classical

variable {d n : ℕ}

/-- Any `d+2` points have an affine dependence with constant row sums. -/
theorem dependence {p : Fin n → E d} (hl : Layout p) (y : Fin (d+2) → Fin n)
    (hy : Function.Injective y) : ∃ (f : Fin (d+2) → ℝ) (c : ℝ), (∃ i, f i ≠ 0) ∧ ∑ i, f i = 0 ∧
      ∀ x : Fin n, ∑ i, (1 - dist (p x) (p (y i)) ^ 2) * f i = c := by
  have hinj : Function.Injective (p ∘ y) := hl.inj.comp hy
  have hsub : univ.image (p ∘ y) ⊆ univ.image p := by
    intro z hz; obtain ⟨i, -, rfl⟩ := mem_image.1 hz; exact mem_image_of_mem _ (mem_univ _)
  obtain ⟨f, c, dep, -⟩ := affine_rows hsub (by rw [card_image_of_injective _ hinj]; simp)
  refine ⟨fun i => f (p (y i)), c, ?_, ?_, fun x => ?_⟩
  · obtain ⟨z, hz, hne⟩ := dep.nonzero
    obtain ⟨i, -, rfl⟩ := mem_image.1 (dep.lives z hz hne)
    exact ⟨i, hne⟩
  · change ∑ i, f ((p ∘ y) i) = 0
    rw [← sum_image (f := f) (g := p ∘ y) hinj.injOn]
    exact (sum_subset hsub fun z hZ hz =>
      Classical.byContradiction fun hne => hz (dep.lives _ hZ hne)).trans dep.total
  · have he := (dep.lives.restrict hsub (p x)).trans (dep.rows _ (mem_image_of_mem _ (mem_univ x)))
    rw [Next.row, sum_image hinj.injOn] at he
    exact he

/-- The pair of a certificate has weight one. -/
theorem unit_of {G : ℕ} {p : Fin n → E d} (hl : Layout p) (hs : Shows (row G) p)
    {U c : ℕ} {a b : Fin n} (h : only d n (Fast.row G) U c a b = true) :
    dist (p a) (p b) ^ 2 = 2 := by
  rw [show Fast.row G = row G from funext fun i => Fast.row_eq _ i] at h
  obtain ⟨_, _, _, _, h2, _⟩ := only_sound hl hs h
  exact (painted_two p a b).1 h2

theorem zero_of {G : ℕ} {p : Fin n → E d} (hl : Layout p) (hs : Shows (row G) p) {i j : Fin n}
    (h : (row G i).testBit j = false) : dist (p i) (p j) ^ 2 = 1 := by
  rw [touch_of hl hs h]; norm_num

theorem long_of {G : ℕ} {p : Fin n → E d} (hs : Shows (row G) p) {i j : Fin n}
    (h : i ≠ j ∧ (row G i).testBit j = true) : 1 < dist (p i) (p j) ^ 2 := by
  have := ((hs i j).1 h.2).resolve_left h.1
  nlinarith

theorem self_of (p : Fin n → E d) (i : Fin n) : dist (p i) (p i) ^ 2 = 0 := by simp

end ContactProofs.Enum
