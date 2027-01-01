/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.SmallRigid

/-! # The three small arrangements: ranks, rigidity and the stress of the singular one -/

open Classical Finset Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA.Small

def nine : Table 9 where
  Y := ![![0,0,0],![6,0,0],![-3,3,0],![0,2,-2],![3,-1,-2],![3,-1,2],![3,-3,0],![3,3,0],![0,2,2]]
  c := ![1,3,6]
  N := 36
  hc := by decide
  hN := by decide

theorem nine_gap : ∀ i j, i ≠ j → (nine.N:ℤ) ≤ nine.sq i j := by decide

theorem nine_sep : SepL nine.pt := nine.pt_sep nine_gap

theorem nine_card : (pairsL 0 nine.pt).card = 21 := by
  rw [nine.pt_pairs nine_gap]
  decide

theorem nine_eq (x : Fin 9 → Fin 3 → ℝ)
    (h : ∀ i j, nine.sq i j = nine.N → ∑ k, nine.c k * (((nine.Y i k - nine.Y j k : ℤ) : ℝ) * (x i k - x j k)) = 0) :
    ∃ b0 b1 b2 w01 w02 w12 s : ℝ,
      x 0 0 = (1)*b0 ∧
      x 0 1 = (1)*b1 ∧
      x 0 2 = (1)*b2 ∧
      x 1 0 = (1)*b0 ∧
      x 1 1 = (1)*b1 + (-6)*w01 ∧
      x 1 2 = (1)*b2 + (-6)*w02 ∧
      x 2 0 = (1)*b0 + (9)*w01 ∧
      x 2 1 = (1)*b1 + (3)*w01 ∧
      x 2 2 = (1)*b2 + (3)*w02 + (-9)*w12 + (3)*s ∧
      x 3 0 = (1)*b0 + (6)*w01 + (-12)*w02 + (-6)*s ∧
      x 3 1 = (1)*b1 + (-12)*w12 + (2)*s ∧
      x 3 2 = (1)*b2 + (-6)*w12 + (1)*s ∧
      x 4 0 = (1)*b0 + (-3)*w01 + (-12)*w02 ∧
      x 4 1 = (1)*b1 + (-3)*w01 + (-12)*w12 + (4)*s ∧
      x 4 2 = (1)*b2 + (-3)*w02 + (3)*w12 + (-1)*s ∧
      x 5 0 = (1)*b0 + (-3)*w01 + (12)*w02 ∧
      x 5 1 = (1)*b1 + (-3)*w01 + (12)*w12 + (-4)*s ∧
      x 5 2 = (1)*b2 + (-3)*w02 + (3)*w12 + (-1)*s ∧
      x 6 0 = (1)*b0 + (-9)*w01 ∧
      x 6 1 = (1)*b1 + (-3)*w01 ∧
      x 6 2 = (1)*b2 + (-3)*w02 + (9)*w12 + (-3)*s ∧
      x 7 0 = (1)*b0 + (9)*w01 ∧
      x 7 1 = (1)*b1 + (-3)*w01 ∧
      x 7 2 = (1)*b2 + (-3)*w02 + (-9)*w12 ∧
      x 8 0 = (1)*b0 + (6)*w01 + (12)*w02 + (6)*s ∧
      x 8 1 = (1)*b1 + (12)*w12 + (-2)*s ∧
      x 8 2 = (1)*b2 + (-6)*w12 + (1)*s := by
  refine nine_solve x ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have e := h 0 1 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((-6:ℤ):ℝ) * (x 0 0 - x 1 0)) + ((3:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 0 1 - x 1 1)) + ((6:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 0 2 - x 1 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 0 2 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((3:ℤ):ℝ) * (x 0 0 - x 2 0)) + ((3:ℕ):ℝ) * (((-3:ℤ):ℝ) * (x 0 1 - x 2 1)) + ((6:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 0 2 - x 2 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 0 3 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 0 0 - x 3 0)) + ((3:ℕ):ℝ) * (((-2:ℤ):ℝ) * (x 0 1 - x 3 1)) + ((6:ℕ):ℝ) * (((2:ℤ):ℝ) * (x 0 2 - x 3 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 0 4 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((-3:ℤ):ℝ) * (x 0 0 - x 4 0)) + ((3:ℕ):ℝ) * (((1:ℤ):ℝ) * (x 0 1 - x 4 1)) + ((6:ℕ):ℝ) * (((2:ℤ):ℝ) * (x 0 2 - x 4 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 0 5 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((-3:ℤ):ℝ) * (x 0 0 - x 5 0)) + ((3:ℕ):ℝ) * (((1:ℤ):ℝ) * (x 0 1 - x 5 1)) + ((6:ℕ):ℝ) * (((-2:ℤ):ℝ) * (x 0 2 - x 5 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 0 6 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((-3:ℤ):ℝ) * (x 0 0 - x 6 0)) + ((3:ℕ):ℝ) * (((3:ℤ):ℝ) * (x 0 1 - x 6 1)) + ((6:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 0 2 - x 6 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 0 7 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((-3:ℤ):ℝ) * (x 0 0 - x 7 0)) + ((3:ℕ):ℝ) * (((-3:ℤ):ℝ) * (x 0 1 - x 7 1)) + ((6:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 0 2 - x 7 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 0 8 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 0 0 - x 8 0)) + ((3:ℕ):ℝ) * (((-2:ℤ):ℝ) * (x 0 1 - x 8 1)) + ((6:ℕ):ℝ) * (((-2:ℤ):ℝ) * (x 0 2 - x 8 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 1 4 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((3:ℤ):ℝ) * (x 1 0 - x 4 0)) + ((3:ℕ):ℝ) * (((1:ℤ):ℝ) * (x 1 1 - x 4 1)) + ((6:ℕ):ℝ) * (((2:ℤ):ℝ) * (x 1 2 - x 4 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 1 5 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((3:ℤ):ℝ) * (x 1 0 - x 5 0)) + ((3:ℕ):ℝ) * (((1:ℤ):ℝ) * (x 1 1 - x 5 1)) + ((6:ℕ):ℝ) * (((-2:ℤ):ℝ) * (x 1 2 - x 5 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 1 6 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((3:ℤ):ℝ) * (x 1 0 - x 6 0)) + ((3:ℕ):ℝ) * (((3:ℤ):ℝ) * (x 1 1 - x 6 1)) + ((6:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 1 2 - x 6 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 1 7 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((3:ℤ):ℝ) * (x 1 0 - x 7 0)) + ((3:ℕ):ℝ) * (((-3:ℤ):ℝ) * (x 1 1 - x 7 1)) + ((6:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 1 2 - x 7 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 2 3 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((-3:ℤ):ℝ) * (x 2 0 - x 3 0)) + ((3:ℕ):ℝ) * (((1:ℤ):ℝ) * (x 2 1 - x 3 1)) + ((6:ℕ):ℝ) * (((2:ℤ):ℝ) * (x 2 2 - x 3 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 2 7 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((-6:ℤ):ℝ) * (x 2 0 - x 7 0)) + ((3:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 2 1 - x 7 1)) + ((6:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 2 2 - x 7 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 2 8 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((-3:ℤ):ℝ) * (x 2 0 - x 8 0)) + ((3:ℕ):ℝ) * (((1:ℤ):ℝ) * (x 2 1 - x 8 1)) + ((6:ℕ):ℝ) * (((-2:ℤ):ℝ) * (x 2 2 - x 8 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 3 4 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((-3:ℤ):ℝ) * (x 3 0 - x 4 0)) + ((3:ℕ):ℝ) * (((3:ℤ):ℝ) * (x 3 1 - x 4 1)) + ((6:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 3 2 - x 4 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 3 7 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((-3:ℤ):ℝ) * (x 3 0 - x 7 0)) + ((3:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 3 1 - x 7 1)) + ((6:ℕ):ℝ) * (((-2:ℤ):ℝ) * (x 3 2 - x 7 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 4 6 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 4 0 - x 6 0)) + ((3:ℕ):ℝ) * (((2:ℤ):ℝ) * (x 4 1 - x 6 1)) + ((6:ℕ):ℝ) * (((-2:ℤ):ℝ) * (x 4 2 - x 6 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 5 6 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 5 0 - x 6 0)) + ((3:ℕ):ℝ) * (((2:ℤ):ℝ) * (x 5 1 - x 6 1)) + ((6:ℕ):ℝ) * (((2:ℤ):ℝ) * (x 5 2 - x 6 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 5 8 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((3:ℤ):ℝ) * (x 5 0 - x 8 0)) + ((3:ℕ):ℝ) * (((-3:ℤ):ℝ) * (x 5 1 - x 8 1)) + ((6:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 5 2 - x 8 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 7 8 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((3:ℤ):ℝ) * (x 7 0 - x 8 0)) + ((3:ℕ):ℝ) * (((1:ℤ):ℝ) * (x 7 1 - x 8 1)) + ((6:ℕ):ℝ) * (((-2:ℤ):ℝ) * (x 7 2 - x 8 2)) = 0 at e
    push_cast at e
    linear_combination e

def octa : Table 9 where
  Y := ![![0,-1,0],![0,0,-1],![0,0,1],![0,1,0],![1,0,0],![1,1,-1],![1,1,1],![1,2,0],![2,1,0]]
  c := ![1,1,1]
  N := 2
  hc := by decide
  hN := by decide

theorem octa_gap : ∀ i j, i ≠ j → (octa.N:ℤ) ≤ octa.sq i j := by decide

theorem octa_sep : SepL octa.pt := octa.pt_sep octa_gap

theorem octa_card : (pairsL 0 octa.pt).card = 21 := by
  rw [octa.pt_pairs octa_gap]
  decide

theorem octa_eq (x : Fin 9 → Fin 3 → ℝ)
    (h : ∀ i j, octa.sq i j = octa.N → ∑ k, octa.c k * (((octa.Y i k - octa.Y j k : ℤ) : ℝ) * (x i k - x j k)) = 0) :
    ∃ b0 b1 b2 w01 w02 w12 : ℝ,
      x 0 0 = (1)*b0 + (-1)*w01 ∧
      x 0 1 = (1)*b1 ∧
      x 0 2 = (1)*b2 + (1)*w12 ∧
      x 1 0 = (1)*b0 + (-1)*w02 ∧
      x 1 1 = (1)*b1 + (-1)*w12 ∧
      x 1 2 = (1)*b2 ∧
      x 2 0 = (1)*b0 + (1)*w02 ∧
      x 2 1 = (1)*b1 + (1)*w12 ∧
      x 2 2 = (1)*b2 ∧
      x 3 0 = (1)*b0 + (1)*w01 ∧
      x 3 1 = (1)*b1 ∧
      x 3 2 = (1)*b2 + (-1)*w12 ∧
      x 4 0 = (1)*b0 ∧
      x 4 1 = (1)*b1 + (-1)*w01 ∧
      x 4 2 = (1)*b2 + (-1)*w02 ∧
      x 5 0 = (1)*b0 + (1)*w01 + (-1)*w02 ∧
      x 5 1 = (1)*b1 + (-1)*w01 + (-1)*w12 ∧
      x 5 2 = (1)*b2 + (-1)*w02 + (-1)*w12 ∧
      x 6 0 = (1)*b0 + (1)*w01 + (1)*w02 ∧
      x 6 1 = (1)*b1 + (-1)*w01 + (1)*w12 ∧
      x 6 2 = (1)*b2 + (-1)*w02 + (-1)*w12 ∧
      x 7 0 = (1)*b0 + (2)*w01 ∧
      x 7 1 = (1)*b1 + (-1)*w01 ∧
      x 7 2 = (1)*b2 + (-1)*w02 + (-2)*w12 ∧
      x 8 0 = (1)*b0 + (1)*w01 ∧
      x 8 1 = (1)*b1 + (-2)*w01 ∧
      x 8 2 = (1)*b2 + (-2)*w02 + (-1)*w12 := by
  refine octa_solve x ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have e := h 0 1 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 0 0 - x 1 0)) + ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 0 1 - x 1 1)) + ((1:ℕ):ℝ) * (((1:ℤ):ℝ) * (x 0 2 - x 1 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 0 2 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 0 0 - x 2 0)) + ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 0 1 - x 2 1)) + ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 0 2 - x 2 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 0 4 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 0 0 - x 4 0)) + ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 0 1 - x 4 1)) + ((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 0 2 - x 4 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 1 3 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 1 0 - x 3 0)) + ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 1 1 - x 3 1)) + ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 1 2 - x 3 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 1 4 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 1 0 - x 4 0)) + ((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 1 1 - x 4 1)) + ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 1 2 - x 4 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 1 5 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 1 0 - x 5 0)) + ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 1 1 - x 5 1)) + ((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 1 2 - x 5 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 2 3 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 2 0 - x 3 0)) + ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 2 1 - x 3 1)) + ((1:ℕ):ℝ) * (((1:ℤ):ℝ) * (x 2 2 - x 3 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 2 4 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 2 0 - x 4 0)) + ((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 2 1 - x 4 1)) + ((1:ℕ):ℝ) * (((1:ℤ):ℝ) * (x 2 2 - x 4 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 2 6 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 2 0 - x 6 0)) + ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 2 1 - x 6 1)) + ((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 2 2 - x 6 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 3 4 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 3 0 - x 4 0)) + ((1:ℕ):ℝ) * (((1:ℤ):ℝ) * (x 3 1 - x 4 1)) + ((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 3 2 - x 4 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 3 5 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 3 0 - x 5 0)) + ((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 3 1 - x 5 1)) + ((1:ℕ):ℝ) * (((1:ℤ):ℝ) * (x 3 2 - x 5 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 3 6 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 3 0 - x 6 0)) + ((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 3 1 - x 6 1)) + ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 3 2 - x 6 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 3 7 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 3 0 - x 7 0)) + ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 3 1 - x 7 1)) + ((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 3 2 - x 7 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 4 5 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 4 0 - x 5 0)) + ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 4 1 - x 5 1)) + ((1:ℕ):ℝ) * (((1:ℤ):ℝ) * (x 4 2 - x 5 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 4 6 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 4 0 - x 6 0)) + ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 4 1 - x 6 1)) + ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 4 2 - x 6 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 4 8 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 4 0 - x 8 0)) + ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 4 1 - x 8 1)) + ((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 4 2 - x 8 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 5 7 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 5 0 - x 7 0)) + ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 5 1 - x 7 1)) + ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 5 2 - x 7 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 5 8 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 5 0 - x 8 0)) + ((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 5 1 - x 8 1)) + ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 5 2 - x 8 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 6 7 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 6 0 - x 7 0)) + ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 6 1 - x 7 1)) + ((1:ℕ):ℝ) * (((1:ℤ):ℝ) * (x 6 2 - x 7 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 6 8 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 6 0 - x 8 0)) + ((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 6 1 - x 8 1)) + ((1:ℕ):ℝ) * (((1:ℤ):ℝ) * (x 6 2 - x 8 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 7 8 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 7 0 - x 8 0)) + ((1:ℕ):ℝ) * (((1:ℤ):ℝ) * (x 7 1 - x 8 1)) + ((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 7 2 - x 8 2)) = 0 at e
    push_cast at e
    linear_combination e

def ten : Table 10 where
  Y := ![![-1,0,0],![0,-1,0],![0,0,-1],![0,0,1],![0,1,0],![1,0,0],![1,1,-1],![1,1,1],![1,2,0],![2,1,0]]
  c := ![1,1,1]
  N := 2
  hc := by decide
  hN := by decide

theorem ten_gap : ∀ i j, i ≠ j → (ten.N:ℤ) ≤ ten.sq i j := by decide

theorem ten_sep : SepL ten.pt := ten.pt_sep ten_gap

theorem ten_card : (pairsL 0 ten.pt).card = 25 := by
  rw [ten.pt_pairs ten_gap]
  decide

theorem ten_eq (x : Fin 10 → Fin 3 → ℝ)
    (h : ∀ i j, ten.sq i j = ten.N → ∑ k, ten.c k * (((ten.Y i k - ten.Y j k : ℤ) : ℝ) * (x i k - x j k)) = 0) :
    ∃ b0 b1 b2 w01 w02 w12 : ℝ,
      x 0 0 = (1)*b0 ∧
      x 0 1 = (1)*b1 + (1)*w01 ∧
      x 0 2 = (1)*b2 + (1)*w02 ∧
      x 1 0 = (1)*b0 + (-1)*w01 ∧
      x 1 1 = (1)*b1 ∧
      x 1 2 = (1)*b2 + (1)*w12 ∧
      x 2 0 = (1)*b0 + (-1)*w02 ∧
      x 2 1 = (1)*b1 + (-1)*w12 ∧
      x 2 2 = (1)*b2 ∧
      x 3 0 = (1)*b0 + (1)*w02 ∧
      x 3 1 = (1)*b1 + (1)*w12 ∧
      x 3 2 = (1)*b2 ∧
      x 4 0 = (1)*b0 + (1)*w01 ∧
      x 4 1 = (1)*b1 ∧
      x 4 2 = (1)*b2 + (-1)*w12 ∧
      x 5 0 = (1)*b0 ∧
      x 5 1 = (1)*b1 + (-1)*w01 ∧
      x 5 2 = (1)*b2 + (-1)*w02 ∧
      x 6 0 = (1)*b0 + (1)*w01 + (-1)*w02 ∧
      x 6 1 = (1)*b1 + (-1)*w01 + (-1)*w12 ∧
      x 6 2 = (1)*b2 + (-1)*w02 + (-1)*w12 ∧
      x 7 0 = (1)*b0 + (1)*w01 + (1)*w02 ∧
      x 7 1 = (1)*b1 + (-1)*w01 + (1)*w12 ∧
      x 7 2 = (1)*b2 + (-1)*w02 + (-1)*w12 ∧
      x 8 0 = (1)*b0 + (2)*w01 ∧
      x 8 1 = (1)*b1 + (-1)*w01 ∧
      x 8 2 = (1)*b2 + (-1)*w02 + (-2)*w12 ∧
      x 9 0 = (1)*b0 + (1)*w01 ∧
      x 9 1 = (1)*b1 + (-2)*w01 ∧
      x 9 2 = (1)*b2 + (-2)*w02 + (-1)*w12 := by
  refine ten_solve x ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have e := h 0 1 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 0 0 - x 1 0)) + ((1:ℕ):ℝ) * (((1:ℤ):ℝ) * (x 0 1 - x 1 1)) + ((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 0 2 - x 1 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 0 2 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 0 0 - x 2 0)) + ((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 0 1 - x 2 1)) + ((1:ℕ):ℝ) * (((1:ℤ):ℝ) * (x 0 2 - x 2 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 0 3 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 0 0 - x 3 0)) + ((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 0 1 - x 3 1)) + ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 0 2 - x 3 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 0 4 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 0 0 - x 4 0)) + ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 0 1 - x 4 1)) + ((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 0 2 - x 4 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 1 2 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 1 0 - x 2 0)) + ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 1 1 - x 2 1)) + ((1:ℕ):ℝ) * (((1:ℤ):ℝ) * (x 1 2 - x 2 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 1 3 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 1 0 - x 3 0)) + ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 1 1 - x 3 1)) + ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 1 2 - x 3 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 1 5 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 1 0 - x 5 0)) + ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 1 1 - x 5 1)) + ((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 1 2 - x 5 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 2 4 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 2 0 - x 4 0)) + ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 2 1 - x 4 1)) + ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 2 2 - x 4 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 2 5 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 2 0 - x 5 0)) + ((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 2 1 - x 5 1)) + ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 2 2 - x 5 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 2 6 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 2 0 - x 6 0)) + ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 2 1 - x 6 1)) + ((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 2 2 - x 6 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 3 4 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 3 0 - x 4 0)) + ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 3 1 - x 4 1)) + ((1:ℕ):ℝ) * (((1:ℤ):ℝ) * (x 3 2 - x 4 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 3 5 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 3 0 - x 5 0)) + ((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 3 1 - x 5 1)) + ((1:ℕ):ℝ) * (((1:ℤ):ℝ) * (x 3 2 - x 5 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 3 7 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 3 0 - x 7 0)) + ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 3 1 - x 7 1)) + ((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 3 2 - x 7 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 4 5 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 4 0 - x 5 0)) + ((1:ℕ):ℝ) * (((1:ℤ):ℝ) * (x 4 1 - x 5 1)) + ((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 4 2 - x 5 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 4 6 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 4 0 - x 6 0)) + ((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 4 1 - x 6 1)) + ((1:ℕ):ℝ) * (((1:ℤ):ℝ) * (x 4 2 - x 6 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 4 7 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 4 0 - x 7 0)) + ((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 4 1 - x 7 1)) + ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 4 2 - x 7 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 4 8 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 4 0 - x 8 0)) + ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 4 1 - x 8 1)) + ((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 4 2 - x 8 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 5 6 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 5 0 - x 6 0)) + ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 5 1 - x 6 1)) + ((1:ℕ):ℝ) * (((1:ℤ):ℝ) * (x 5 2 - x 6 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 5 7 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 5 0 - x 7 0)) + ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 5 1 - x 7 1)) + ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 5 2 - x 7 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 5 9 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 5 0 - x 9 0)) + ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 5 1 - x 9 1)) + ((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 5 2 - x 9 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 6 8 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 6 0 - x 8 0)) + ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 6 1 - x 8 1)) + ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 6 2 - x 8 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 6 9 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 6 0 - x 9 0)) + ((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 6 1 - x 9 1)) + ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 6 2 - x 9 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 7 8 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 7 0 - x 8 0)) + ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 7 1 - x 8 1)) + ((1:ℕ):ℝ) * (((1:ℤ):ℝ) * (x 7 2 - x 8 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 7 9 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 7 0 - x 9 0)) + ((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 7 1 - x 9 1)) + ((1:ℕ):ℝ) * (((1:ℤ):ℝ) * (x 7 2 - x 9 2)) = 0 at e
    push_cast at e
    linear_combination e
  · have e := h 8 9 (by decide)
    rw [Fin.sum_univ_three] at e
    change ((1:ℕ):ℝ) * (((-1:ℤ):ℝ) * (x 8 0 - x 9 0)) + ((1:ℕ):ℝ) * (((1:ℤ):ℝ) * (x 8 1 - x 9 1)) + ((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 8 2 - x 9 2)) = 0 at e
    push_cast at e
    linear_combination e

def flexTable : Fin 9 → Fin 3 → ℤ := ![![0,0,0],![0,0,0],![0,0,3],![-6,2,1],![0,4,-1],![0,-4,-1],![0,0,-3],![0,0,0],![6,-2,1]]

/-- The stress excludes a second-order extension of the flex. -/
theorem nine_stress (x : Fin 9 → Fin 3 → ℝ) (s : ℝ)
    (h : ∀ i j, nine.sq i j = nine.N → s^2 * ∑ k, nine.c k * ((flexTable i k - flexTable j k : ℤ) : ℝ)^2 +
      2 * ∑ k, nine.c k * (((nine.Y i k - nine.Y j k : ℤ) : ℝ) * (x i k - x j k)) = 0) : s = 0 := by
  have e0 := h 0 1 (by decide)
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at e0
  change s^2 * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)^2 + ((3:ℕ):ℝ) * ((0:ℤ):ℝ)^2 + ((6:ℕ):ℝ) * ((0:ℤ):ℝ)^2) + 2 * (((1:ℕ):ℝ) * (((-6:ℤ):ℝ) * (x 0 0 - x 1 0)) + ((3:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 0 1 - x 1 1)) + ((6:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 0 2 - x 1 2))) = 0 at e0
  push_cast at e0
  have e1 := h 0 2 (by decide)
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at e1
  change s^2 * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)^2 + ((3:ℕ):ℝ) * ((0:ℤ):ℝ)^2 + ((6:ℕ):ℝ) * ((-3:ℤ):ℝ)^2) + 2 * (((1:ℕ):ℝ) * (((3:ℤ):ℝ) * (x 0 0 - x 2 0)) + ((3:ℕ):ℝ) * (((-3:ℤ):ℝ) * (x 0 1 - x 2 1)) + ((6:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 0 2 - x 2 2))) = 0 at e1
  push_cast at e1
  have e2 := h 0 3 (by decide)
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at e2
  change s^2 * (((1:ℕ):ℝ) * ((6:ℤ):ℝ)^2 + ((3:ℕ):ℝ) * ((-2:ℤ):ℝ)^2 + ((6:ℕ):ℝ) * ((-1:ℤ):ℝ)^2) + 2 * (((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 0 0 - x 3 0)) + ((3:ℕ):ℝ) * (((-2:ℤ):ℝ) * (x 0 1 - x 3 1)) + ((6:ℕ):ℝ) * (((2:ℤ):ℝ) * (x 0 2 - x 3 2))) = 0 at e2
  push_cast at e2
  have e3 := h 0 4 (by decide)
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at e3
  change s^2 * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)^2 + ((3:ℕ):ℝ) * ((-4:ℤ):ℝ)^2 + ((6:ℕ):ℝ) * ((1:ℤ):ℝ)^2) + 2 * (((1:ℕ):ℝ) * (((-3:ℤ):ℝ) * (x 0 0 - x 4 0)) + ((3:ℕ):ℝ) * (((1:ℤ):ℝ) * (x 0 1 - x 4 1)) + ((6:ℕ):ℝ) * (((2:ℤ):ℝ) * (x 0 2 - x 4 2))) = 0 at e3
  push_cast at e3
  have e4 := h 0 5 (by decide)
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at e4
  change s^2 * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)^2 + ((3:ℕ):ℝ) * ((4:ℤ):ℝ)^2 + ((6:ℕ):ℝ) * ((1:ℤ):ℝ)^2) + 2 * (((1:ℕ):ℝ) * (((-3:ℤ):ℝ) * (x 0 0 - x 5 0)) + ((3:ℕ):ℝ) * (((1:ℤ):ℝ) * (x 0 1 - x 5 1)) + ((6:ℕ):ℝ) * (((-2:ℤ):ℝ) * (x 0 2 - x 5 2))) = 0 at e4
  push_cast at e4
  have e5 := h 0 6 (by decide)
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at e5
  change s^2 * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)^2 + ((3:ℕ):ℝ) * ((0:ℤ):ℝ)^2 + ((6:ℕ):ℝ) * ((3:ℤ):ℝ)^2) + 2 * (((1:ℕ):ℝ) * (((-3:ℤ):ℝ) * (x 0 0 - x 6 0)) + ((3:ℕ):ℝ) * (((3:ℤ):ℝ) * (x 0 1 - x 6 1)) + ((6:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 0 2 - x 6 2))) = 0 at e5
  push_cast at e5
  have e6 := h 0 7 (by decide)
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at e6
  change s^2 * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)^2 + ((3:ℕ):ℝ) * ((0:ℤ):ℝ)^2 + ((6:ℕ):ℝ) * ((0:ℤ):ℝ)^2) + 2 * (((1:ℕ):ℝ) * (((-3:ℤ):ℝ) * (x 0 0 - x 7 0)) + ((3:ℕ):ℝ) * (((-3:ℤ):ℝ) * (x 0 1 - x 7 1)) + ((6:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 0 2 - x 7 2))) = 0 at e6
  push_cast at e6
  have e7 := h 0 8 (by decide)
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at e7
  change s^2 * (((1:ℕ):ℝ) * ((-6:ℤ):ℝ)^2 + ((3:ℕ):ℝ) * ((2:ℤ):ℝ)^2 + ((6:ℕ):ℝ) * ((-1:ℤ):ℝ)^2) + 2 * (((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 0 0 - x 8 0)) + ((3:ℕ):ℝ) * (((-2:ℤ):ℝ) * (x 0 1 - x 8 1)) + ((6:ℕ):ℝ) * (((-2:ℤ):ℝ) * (x 0 2 - x 8 2))) = 0 at e7
  push_cast at e7
  have e10 := h 1 6 (by decide)
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at e10
  change s^2 * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)^2 + ((3:ℕ):ℝ) * ((0:ℤ):ℝ)^2 + ((6:ℕ):ℝ) * ((3:ℤ):ℝ)^2) + 2 * (((1:ℕ):ℝ) * (((3:ℤ):ℝ) * (x 1 0 - x 6 0)) + ((3:ℕ):ℝ) * (((3:ℤ):ℝ) * (x 1 1 - x 6 1)) + ((6:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 1 2 - x 6 2))) = 0 at e10
  push_cast at e10
  have e11 := h 1 7 (by decide)
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at e11
  change s^2 * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)^2 + ((3:ℕ):ℝ) * ((0:ℤ):ℝ)^2 + ((6:ℕ):ℝ) * ((0:ℤ):ℝ)^2) + 2 * (((1:ℕ):ℝ) * (((3:ℤ):ℝ) * (x 1 0 - x 7 0)) + ((3:ℕ):ℝ) * (((-3:ℤ):ℝ) * (x 1 1 - x 7 1)) + ((6:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 1 2 - x 7 2))) = 0 at e11
  push_cast at e11
  have e12 := h 2 3 (by decide)
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at e12
  change s^2 * (((1:ℕ):ℝ) * ((6:ℤ):ℝ)^2 + ((3:ℕ):ℝ) * ((-2:ℤ):ℝ)^2 + ((6:ℕ):ℝ) * ((2:ℤ):ℝ)^2) + 2 * (((1:ℕ):ℝ) * (((-3:ℤ):ℝ) * (x 2 0 - x 3 0)) + ((3:ℕ):ℝ) * (((1:ℤ):ℝ) * (x 2 1 - x 3 1)) + ((6:ℕ):ℝ) * (((2:ℤ):ℝ) * (x 2 2 - x 3 2))) = 0 at e12
  push_cast at e12
  have e13 := h 2 7 (by decide)
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at e13
  change s^2 * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)^2 + ((3:ℕ):ℝ) * ((0:ℤ):ℝ)^2 + ((6:ℕ):ℝ) * ((3:ℤ):ℝ)^2) + 2 * (((1:ℕ):ℝ) * (((-6:ℤ):ℝ) * (x 2 0 - x 7 0)) + ((3:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 2 1 - x 7 1)) + ((6:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 2 2 - x 7 2))) = 0 at e13
  push_cast at e13
  have e14 := h 2 8 (by decide)
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at e14
  change s^2 * (((1:ℕ):ℝ) * ((-6:ℤ):ℝ)^2 + ((3:ℕ):ℝ) * ((2:ℤ):ℝ)^2 + ((6:ℕ):ℝ) * ((2:ℤ):ℝ)^2) + 2 * (((1:ℕ):ℝ) * (((-3:ℤ):ℝ) * (x 2 0 - x 8 0)) + ((3:ℕ):ℝ) * (((1:ℤ):ℝ) * (x 2 1 - x 8 1)) + ((6:ℕ):ℝ) * (((-2:ℤ):ℝ) * (x 2 2 - x 8 2))) = 0 at e14
  push_cast at e14
  have e15 := h 3 4 (by decide)
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at e15
  change s^2 * (((1:ℕ):ℝ) * ((-6:ℤ):ℝ)^2 + ((3:ℕ):ℝ) * ((-2:ℤ):ℝ)^2 + ((6:ℕ):ℝ) * ((2:ℤ):ℝ)^2) + 2 * (((1:ℕ):ℝ) * (((-3:ℤ):ℝ) * (x 3 0 - x 4 0)) + ((3:ℕ):ℝ) * (((3:ℤ):ℝ) * (x 3 1 - x 4 1)) + ((6:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 3 2 - x 4 2))) = 0 at e15
  push_cast at e15
  have e17 := h 4 6 (by decide)
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at e17
  change s^2 * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)^2 + ((3:ℕ):ℝ) * ((4:ℤ):ℝ)^2 + ((6:ℕ):ℝ) * ((2:ℤ):ℝ)^2) + 2 * (((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 4 0 - x 6 0)) + ((3:ℕ):ℝ) * (((2:ℤ):ℝ) * (x 4 1 - x 6 1)) + ((6:ℕ):ℝ) * (((-2:ℤ):ℝ) * (x 4 2 - x 6 2))) = 0 at e17
  push_cast at e17
  have e18 := h 5 6 (by decide)
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at e18
  change s^2 * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)^2 + ((3:ℕ):ℝ) * ((-4:ℤ):ℝ)^2 + ((6:ℕ):ℝ) * ((2:ℤ):ℝ)^2) + 2 * (((1:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 5 0 - x 6 0)) + ((3:ℕ):ℝ) * (((2:ℤ):ℝ) * (x 5 1 - x 6 1)) + ((6:ℕ):ℝ) * (((2:ℤ):ℝ) * (x 5 2 - x 6 2))) = 0 at e18
  push_cast at e18
  have e19 := h 5 8 (by decide)
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at e19
  change s^2 * (((1:ℕ):ℝ) * ((-6:ℤ):ℝ)^2 + ((3:ℕ):ℝ) * ((-2:ℤ):ℝ)^2 + ((6:ℕ):ℝ) * ((-2:ℤ):ℝ)^2) + 2 * (((1:ℕ):ℝ) * (((3:ℤ):ℝ) * (x 5 0 - x 8 0)) + ((3:ℕ):ℝ) * (((-3:ℤ):ℝ) * (x 5 1 - x 8 1)) + ((6:ℕ):ℝ) * (((0:ℤ):ℝ) * (x 5 2 - x 8 2))) = 0 at e19
  push_cast at e19
  have : s^2 = 0 := by
    linear_combination (1/216) * ((2)*e0 + (-2)*e1 + (-3)*e2 + (-3)*e3 + (-3)*e4 + (-2)*e5 + (2)*e6 + (-3)*e7 + (-2)*e10 + (-2)*e11 + (3)*e12 + (-2)*e13 + (3)*e14 + (3)*e15 + (3)*e17 + (3)*e18 + (3)*e19)
  exact pow_eq_zero_iff two_ne_zero |>.mp this

#print axioms nine_eq
#print axioms octa_eq
#print axioms ten_eq
#print axioms nine_card
#print axioms ten_card
#print axioms nine_stress
end ContactProofs.PaperA.Small