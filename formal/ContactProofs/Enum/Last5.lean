/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.Ranks

/-! # The five last graphs with fourteen labels in dimension five -/

open Finset
namespace ContactProofs.Enum
open Next

def g5_0 : ℕ := 0x380e30f02f100c620aa409c813821544162818112128224424820011
def v0_1_7 : Bool := only 5 14 (Fast.row g5_0) 170 0x22864b000 1 7
checked w0_1_7 : v0_1_7
def v0_8_7 : Bool := only 5 14 (Fast.row g5_0) 8580 0xb4351a0 8 7
checked w0_8_7 : v0_8_7
def v0_8_3 : Bool := only 5 14 (Fast.row g5_0) 780 0x115a4c000 8 3
checked w0_8_3 : v0_8_3
theorem dead_g5_0 : Dead 5 14 (row g5_0) := by
  intro p hl hs
  have z : ∀ i j : Fin 14, (row g5_0 i).testBit j = false → Five.W (p i) (p j) = 0 :=
    fun i j h => by rw [Five.W, zero_of hl hs h]; norm_num
  have l : ∀ i j : Fin 14, i ≠ j ∧ (row g5_0 i).testBit j = true → 0 < Five.W (p i) (p j) :=
    fun i j h => by have := long_of hs h; unfold Five.W; linarith
  have m : ∀ i j : Fin 14, i ≠ j → 0 ≤ Five.W (p i) (p j) :=
    fun i j h => by have := hl.sep i j h; unfold Five.W; nlinarith
  have o : ∀ {i j : Fin 14}, dist (p i) (p j) ^ 2 = 2 → Five.W (p i) (p j) = 1 :=
    fun h => by rw [Five.W, h]; norm_num
  have f : Five.Frame (p 1) (p 7) (p 2) (p 3) (p 0) (p 4) :=
    ⟨(o (unit_of hl hs w0_1_7)),
     (z 2 1 (by decide +kernel)),
     (z 2 7 (by decide +kernel)),
     (z 3 1 (by decide +kernel)),
     (z 3 7 (by decide +kernel)),
     (z 0 1 (by decide +kernel)),
     (z 0 7 (by decide +kernel)),
     (z 4 1 (by decide +kernel)),
     (z 4 7 (by decide +kernel)),
     (z 2 3 (by decide +kernel)),
     (z 2 0 (by decide +kernel)),
     (z 2 4 (by decide +kernel)),
     (z 3 0 (by decide +kernel)),
     (z 3 4 (by decide +kernel))⟩
  exact Five.petersen f (l 0 4 (by decide +kernel))
    (z 8 1 (by decide +kernel))
    (o (unit_of hl hs w0_8_7))
    (z 8 2 (by decide +kernel))
    (o (unit_of hl hs w0_8_3))
    (z 8 0 (by decide +kernel))
    (z 8 4 (by decide +kernel))
    (z 11 1 (by decide +kernel))
    (z 11 7 (by decide +kernel))
    (z 11 2 (by decide +kernel))
    (z 11 3 (by decide +kernel))
    (z 11 0 (by decide +kernel))
    (l 11 4 (by decide +kernel))
    (z 12 1 (by decide +kernel))
    (l 12 7 (by decide +kernel))
    (z 12 2 (by decide +kernel))
    (z 12 3 (by decide +kernel))
    (m 12 0 (by decide))
    (m 12 4 (by decide))
    (z 8 12 (by decide +kernel))
    (z 11 12 (by decide +kernel))

def g5_1 : ℕ := 0x28e11f02381c146412a811d023842548263009300a480c8410032003
def v1_2_7 : Bool := only 5 14 (Fast.row g5_1) 180 0x33861c000 2 7
checked w1_2_7 : v1_2_7
def v1_8_7 : Bool := only 5 14 (Fast.row g5_1) 2440 0xc1452a0 8 7
checked w1_8_7 : v1_8_7
def v1_8_4 : Bool := only 5 14 (Fast.row g5_1) 792 0x225a0d100 8 4
checked w1_8_4 : v1_8_4
theorem dead_g5_1 : Dead 5 14 (row g5_1) := by
  intro p hl hs
  have z : ∀ i j : Fin 14, (row g5_1 i).testBit j = false → Five.W (p i) (p j) = 0 :=
    fun i j h => by rw [Five.W, zero_of hl hs h]; norm_num
  have l : ∀ i j : Fin 14, i ≠ j ∧ (row g5_1 i).testBit j = true → 0 < Five.W (p i) (p j) :=
    fun i j h => by have := long_of hs h; unfold Five.W; linarith
  have m : ∀ i j : Fin 14, i ≠ j → 0 ≤ Five.W (p i) (p j) :=
    fun i j h => by have := hl.sep i j h; unfold Five.W; nlinarith
  have o : ∀ {i j : Fin 14}, dist (p i) (p j) ^ 2 = 2 → Five.W (p i) (p j) = 1 :=
    fun h => by rw [Five.W, h]; norm_num
  have f : Five.Frame (p 2) (p 7) (p 3) (p 4) (p 0) (p 1) :=
    ⟨(o (unit_of hl hs w1_2_7)),
     (z 3 2 (by decide +kernel)),
     (z 3 7 (by decide +kernel)),
     (z 4 2 (by decide +kernel)),
     (z 4 7 (by decide +kernel)),
     (z 0 2 (by decide +kernel)),
     (z 0 7 (by decide +kernel)),
     (z 1 2 (by decide +kernel)),
     (z 1 7 (by decide +kernel)),
     (z 3 4 (by decide +kernel)),
     (z 3 0 (by decide +kernel)),
     (z 3 1 (by decide +kernel)),
     (z 4 0 (by decide +kernel)),
     (z 4 1 (by decide +kernel))⟩
  exact Five.petersen f (l 0 1 (by decide +kernel))
    (z 8 2 (by decide +kernel))
    (o (unit_of hl hs w1_8_7))
    (z 8 3 (by decide +kernel))
    (o (unit_of hl hs w1_8_4))
    (z 8 0 (by decide +kernel))
    (z 8 1 (by decide +kernel))
    (z 12 2 (by decide +kernel))
    (z 12 7 (by decide +kernel))
    (z 12 3 (by decide +kernel))
    (z 12 4 (by decide +kernel))
    (z 12 0 (by decide +kernel))
    (l 12 1 (by decide +kernel))
    (z 13 2 (by decide +kernel))
    (l 13 7 (by decide +kernel))
    (z 13 3 (by decide +kernel))
    (z 13 4 (by decide +kernel))
    (m 13 0 (by decide))
    (m 13 1 (by decide))
    (z 8 13 (by decide +kernel))
    (z 12 13 (by decide +kernel))

def g5_2 : ℕ := 0x3c243c483c903f00061c05e0098c115421380a7012a822c400020001
def v2_3_5 : Bool := only 5 14 (Fast.row g5_2) 108 0x118a4b0 3 5
checked w2_3_5 : v2_3_5
def v2_4_5 : Bool := only 5 14 (Fast.row g5_2) 180 0x118a3c0 4 5
checked w2_4_5 : v2_4_5
def v2_5_3 : Bool := only 5 14 (Fast.row g5_2) 108 0x118a4b0 5 3
checked w2_5_3 : v2_5_3
def v2_5_4 : Bool := only 5 14 (Fast.row g5_2) 180 0x118a3c0 5 4
checked w2_5_4 : v2_5_4
theorem dead_g5_2 : Dead 5 14 (row g5_2) := by
  intro p hl hs
  obtain ⟨f, c, ⟨i, hi⟩, h0, h⟩ : ∃ (f : Fin 7 → ℝ) (c : ℝ), (∃ i, f i ≠ 0) ∧ ∑ i, f i = 0 ∧
      ∀ x : Fin 14, ∑ i : Fin 7, (1 - dist (p x) (p (![0, 1, 2, 3, 4, 5, 10] i)) ^ 2) * f i = c :=
    dependence hl _ (by decide)
  rw [Fin.sum_univ_seven] at h0
  have e0 := h 0
  rw [Fin.sum_univ_seven] at e0
  change (1 - dist (p 0) (p 0) ^ 2) * f 0 + (1 - dist (p 0) (p 1) ^ 2) * f 1 + (1 - dist (p 0) (p 2) ^ 2) * f 2 + (1 - dist (p 0) (p 3) ^ 2) * f 3 + (1 - dist (p 0) (p 4) ^ 2) * f 4 + (1 - dist (p 0) (p 5) ^ 2) * f 5 + (1 - dist (p 0) (p 10) ^ 2) * f 6 = c at e0
  rw [show dist (p 0) (p 0) ^ 2 = 0 from self_of p 0,
    show dist (p 0) (p 1) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 0) (p 2) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 0) (p 3) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 0) (p 4) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 0) (p 5) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 0) (p 10) ^ 2 = 1 from zero_of hl hs (by decide +kernel)] at e0
  have e1 := h 1
  rw [Fin.sum_univ_seven] at e1
  change (1 - dist (p 1) (p 0) ^ 2) * f 0 + (1 - dist (p 1) (p 1) ^ 2) * f 1 + (1 - dist (p 1) (p 2) ^ 2) * f 2 + (1 - dist (p 1) (p 3) ^ 2) * f 3 + (1 - dist (p 1) (p 4) ^ 2) * f 4 + (1 - dist (p 1) (p 5) ^ 2) * f 5 + (1 - dist (p 1) (p 10) ^ 2) * f 6 = c at e1
  rw [show dist (p 1) (p 0) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 1) (p 1) ^ 2 = 0 from self_of p 1,
    show dist (p 1) (p 2) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 1) (p 3) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 1) (p 4) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 1) (p 5) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 1) (p 10) ^ 2 = 1 from zero_of hl hs (by decide +kernel)] at e1
  have e2 := h 2
  rw [Fin.sum_univ_seven] at e2
  change (1 - dist (p 2) (p 0) ^ 2) * f 0 + (1 - dist (p 2) (p 1) ^ 2) * f 1 + (1 - dist (p 2) (p 2) ^ 2) * f 2 + (1 - dist (p 2) (p 3) ^ 2) * f 3 + (1 - dist (p 2) (p 4) ^ 2) * f 4 + (1 - dist (p 2) (p 5) ^ 2) * f 5 + (1 - dist (p 2) (p 10) ^ 2) * f 6 = c at e2
  rw [show dist (p 2) (p 0) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 2) (p 1) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 2) (p 2) ^ 2 = 0 from self_of p 2,
    show dist (p 2) (p 3) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 2) (p 4) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 2) (p 5) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 2) (p 10) ^ 2 = 1 from zero_of hl hs (by decide +kernel)] at e2
  have e3 := h 3
  rw [Fin.sum_univ_seven] at e3
  change (1 - dist (p 3) (p 0) ^ 2) * f 0 + (1 - dist (p 3) (p 1) ^ 2) * f 1 + (1 - dist (p 3) (p 2) ^ 2) * f 2 + (1 - dist (p 3) (p 3) ^ 2) * f 3 + (1 - dist (p 3) (p 4) ^ 2) * f 4 + (1 - dist (p 3) (p 5) ^ 2) * f 5 + (1 - dist (p 3) (p 10) ^ 2) * f 6 = c at e3
  rw [show dist (p 3) (p 0) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 3) (p 1) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 3) (p 2) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 3) (p 3) ^ 2 = 0 from self_of p 3,
    show dist (p 3) (p 4) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 3) (p 5) ^ 2 = 2 from unit_of hl hs w2_3_5,
    show dist (p 3) (p 10) ^ 2 = 1 from zero_of hl hs (by decide +kernel)] at e3
  have e4 := h 4
  rw [Fin.sum_univ_seven] at e4
  change (1 - dist (p 4) (p 0) ^ 2) * f 0 + (1 - dist (p 4) (p 1) ^ 2) * f 1 + (1 - dist (p 4) (p 2) ^ 2) * f 2 + (1 - dist (p 4) (p 3) ^ 2) * f 3 + (1 - dist (p 4) (p 4) ^ 2) * f 4 + (1 - dist (p 4) (p 5) ^ 2) * f 5 + (1 - dist (p 4) (p 10) ^ 2) * f 6 = c at e4
  rw [show dist (p 4) (p 0) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 4) (p 1) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 4) (p 2) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 4) (p 3) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 4) (p 4) ^ 2 = 0 from self_of p 4,
    show dist (p 4) (p 5) ^ 2 = 2 from unit_of hl hs w2_4_5,
    show dist (p 4) (p 10) ^ 2 = 1 from zero_of hl hs (by decide +kernel)] at e4
  have e5 := h 5
  rw [Fin.sum_univ_seven] at e5
  change (1 - dist (p 5) (p 0) ^ 2) * f 0 + (1 - dist (p 5) (p 1) ^ 2) * f 1 + (1 - dist (p 5) (p 2) ^ 2) * f 2 + (1 - dist (p 5) (p 3) ^ 2) * f 3 + (1 - dist (p 5) (p 4) ^ 2) * f 4 + (1 - dist (p 5) (p 5) ^ 2) * f 5 + (1 - dist (p 5) (p 10) ^ 2) * f 6 = c at e5
  rw [show dist (p 5) (p 0) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 5) (p 1) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 5) (p 2) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 5) (p 3) ^ 2 = 2 from unit_of hl hs w2_5_3,
    show dist (p 5) (p 4) ^ 2 = 2 from unit_of hl hs w2_5_4,
    show dist (p 5) (p 5) ^ 2 = 0 from self_of p 5,
    show dist (p 5) (p 10) ^ 2 = 1 from zero_of hl hs (by decide +kernel)] at e5
  have e10 := h 10
  rw [Fin.sum_univ_seven] at e10
  change (1 - dist (p 10) (p 0) ^ 2) * f 0 + (1 - dist (p 10) (p 1) ^ 2) * f 1 + (1 - dist (p 10) (p 2) ^ 2) * f 2 + (1 - dist (p 10) (p 3) ^ 2) * f 3 + (1 - dist (p 10) (p 4) ^ 2) * f 4 + (1 - dist (p 10) (p 5) ^ 2) * f 5 + (1 - dist (p 10) (p 10) ^ 2) * f 6 = c at e10
  rw [show dist (p 10) (p 0) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 10) (p 1) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 10) (p 2) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 10) (p 3) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 10) (p 4) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 10) (p 5) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 10) (p 10) ^ 2 = 0 from self_of p 10] at e10
  have a0 : f 0 = 0 := by linarith
  have a1 : f 1 = 0 := by linarith
  have a2 : f 2 = 0 := by linarith
  have a3 : f 3 = 0 := by linarith
  have a4 : f 4 = 0 := by linarith
  have a5 : f 5 = 0 := by linarith
  have a6 : f 6 = 0 := by linarith
  apply hi; fin_cases i
  exacts [a0, a1, a2, a3, a4, a5, a6]

def g5_3 : ℕ := 0x2aa21d42381c16a42744132824c812d02530087009880e0430020001
def v3_4_5 : Bool := only 5 14 (Fast.row g5_3) 184 0x1122690 4 5
checked w3_4_5 : v3_4_5
def v3_4_6 : Bool := only 5 14 (Fast.row g5_3) 344 0x11225a0 4 6
checked w3_4_6 : v3_4_6
def v3_5_4 : Bool := only 5 14 (Fast.row g5_3) 184 0x1122690 5 4
checked w3_5_4 : v3_5_4
def v3_6_4 : Bool := only 5 14 (Fast.row g5_3) 344 0x11225a0 6 4
checked w3_6_4 : v3_6_4
theorem dead_g5_3 : Dead 5 14 (row g5_3) := by
  intro p hl hs
  obtain ⟨f, c, ⟨i, hi⟩, h0, h⟩ : ∃ (f : Fin 7 → ℝ) (c : ℝ), (∃ i, f i ≠ 0) ∧ ∑ i, f i = 0 ∧
      ∀ x : Fin 14, ∑ i : Fin 7, (1 - dist (p x) (p (![0, 1, 2, 3, 4, 5, 6] i)) ^ 2) * f i = c :=
    dependence hl _ (by decide)
  rw [Fin.sum_univ_seven] at h0
  have e0 := h 0
  rw [Fin.sum_univ_seven] at e0
  change (1 - dist (p 0) (p 0) ^ 2) * f 0 + (1 - dist (p 0) (p 1) ^ 2) * f 1 + (1 - dist (p 0) (p 2) ^ 2) * f 2 + (1 - dist (p 0) (p 3) ^ 2) * f 3 + (1 - dist (p 0) (p 4) ^ 2) * f 4 + (1 - dist (p 0) (p 5) ^ 2) * f 5 + (1 - dist (p 0) (p 6) ^ 2) * f 6 = c at e0
  rw [show dist (p 0) (p 0) ^ 2 = 0 from self_of p 0,
    show dist (p 0) (p 1) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 0) (p 2) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 0) (p 3) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 0) (p 4) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 0) (p 5) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 0) (p 6) ^ 2 = 1 from zero_of hl hs (by decide +kernel)] at e0
  have e1 := h 1
  rw [Fin.sum_univ_seven] at e1
  change (1 - dist (p 1) (p 0) ^ 2) * f 0 + (1 - dist (p 1) (p 1) ^ 2) * f 1 + (1 - dist (p 1) (p 2) ^ 2) * f 2 + (1 - dist (p 1) (p 3) ^ 2) * f 3 + (1 - dist (p 1) (p 4) ^ 2) * f 4 + (1 - dist (p 1) (p 5) ^ 2) * f 5 + (1 - dist (p 1) (p 6) ^ 2) * f 6 = c at e1
  rw [show dist (p 1) (p 0) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 1) (p 1) ^ 2 = 0 from self_of p 1,
    show dist (p 1) (p 2) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 1) (p 3) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 1) (p 4) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 1) (p 5) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 1) (p 6) ^ 2 = 1 from zero_of hl hs (by decide +kernel)] at e1
  have e2 := h 2
  rw [Fin.sum_univ_seven] at e2
  change (1 - dist (p 2) (p 0) ^ 2) * f 0 + (1 - dist (p 2) (p 1) ^ 2) * f 1 + (1 - dist (p 2) (p 2) ^ 2) * f 2 + (1 - dist (p 2) (p 3) ^ 2) * f 3 + (1 - dist (p 2) (p 4) ^ 2) * f 4 + (1 - dist (p 2) (p 5) ^ 2) * f 5 + (1 - dist (p 2) (p 6) ^ 2) * f 6 = c at e2
  rw [show dist (p 2) (p 0) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 2) (p 1) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 2) (p 2) ^ 2 = 0 from self_of p 2,
    show dist (p 2) (p 3) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 2) (p 4) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 2) (p 5) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 2) (p 6) ^ 2 = 1 from zero_of hl hs (by decide +kernel)] at e2
  have e3 := h 3
  rw [Fin.sum_univ_seven] at e3
  change (1 - dist (p 3) (p 0) ^ 2) * f 0 + (1 - dist (p 3) (p 1) ^ 2) * f 1 + (1 - dist (p 3) (p 2) ^ 2) * f 2 + (1 - dist (p 3) (p 3) ^ 2) * f 3 + (1 - dist (p 3) (p 4) ^ 2) * f 4 + (1 - dist (p 3) (p 5) ^ 2) * f 5 + (1 - dist (p 3) (p 6) ^ 2) * f 6 = c at e3
  rw [show dist (p 3) (p 0) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 3) (p 1) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 3) (p 2) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 3) (p 3) ^ 2 = 0 from self_of p 3,
    show dist (p 3) (p 4) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 3) (p 5) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 3) (p 6) ^ 2 = 1 from zero_of hl hs (by decide +kernel)] at e3
  have e4 := h 4
  rw [Fin.sum_univ_seven] at e4
  change (1 - dist (p 4) (p 0) ^ 2) * f 0 + (1 - dist (p 4) (p 1) ^ 2) * f 1 + (1 - dist (p 4) (p 2) ^ 2) * f 2 + (1 - dist (p 4) (p 3) ^ 2) * f 3 + (1 - dist (p 4) (p 4) ^ 2) * f 4 + (1 - dist (p 4) (p 5) ^ 2) * f 5 + (1 - dist (p 4) (p 6) ^ 2) * f 6 = c at e4
  rw [show dist (p 4) (p 0) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 4) (p 1) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 4) (p 2) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 4) (p 3) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 4) (p 4) ^ 2 = 0 from self_of p 4,
    show dist (p 4) (p 5) ^ 2 = 2 from unit_of hl hs w3_4_5,
    show dist (p 4) (p 6) ^ 2 = 2 from unit_of hl hs w3_4_6] at e4
  have e5 := h 5
  rw [Fin.sum_univ_seven] at e5
  change (1 - dist (p 5) (p 0) ^ 2) * f 0 + (1 - dist (p 5) (p 1) ^ 2) * f 1 + (1 - dist (p 5) (p 2) ^ 2) * f 2 + (1 - dist (p 5) (p 3) ^ 2) * f 3 + (1 - dist (p 5) (p 4) ^ 2) * f 4 + (1 - dist (p 5) (p 5) ^ 2) * f 5 + (1 - dist (p 5) (p 6) ^ 2) * f 6 = c at e5
  rw [show dist (p 5) (p 0) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 5) (p 1) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 5) (p 2) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 5) (p 3) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 5) (p 4) ^ 2 = 2 from unit_of hl hs w3_5_4,
    show dist (p 5) (p 5) ^ 2 = 0 from self_of p 5,
    show dist (p 5) (p 6) ^ 2 = 1 from zero_of hl hs (by decide +kernel)] at e5
  have e6 := h 6
  rw [Fin.sum_univ_seven] at e6
  change (1 - dist (p 6) (p 0) ^ 2) * f 0 + (1 - dist (p 6) (p 1) ^ 2) * f 1 + (1 - dist (p 6) (p 2) ^ 2) * f 2 + (1 - dist (p 6) (p 3) ^ 2) * f 3 + (1 - dist (p 6) (p 4) ^ 2) * f 4 + (1 - dist (p 6) (p 5) ^ 2) * f 5 + (1 - dist (p 6) (p 6) ^ 2) * f 6 = c at e6
  rw [show dist (p 6) (p 0) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 6) (p 1) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 6) (p 2) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 6) (p 3) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 6) (p 4) ^ 2 = 2 from unit_of hl hs w3_6_4,
    show dist (p 6) (p 5) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 6) (p 6) ^ 2 = 0 from self_of p 6] at e6
  have a0 : f 0 = 0 := by linarith
  have a1 : f 1 = 0 := by linarith
  have a2 : f 2 = 0 := by linarith
  have a3 : f 3 = 0 := by linarith
  have a4 : f 4 = 0 := by linarith
  have a5 : f 5 = 0 := by linarith
  have a6 : f 6 = 0 := by linarith
  apply hi; fin_cases i
  exacts [a0, a1, a2, a3, a4, a5, a6]

def g5_4 : ℕ := 0x24c6194a1a9427180e22152428a8307003e00c501488290432020001
def v4_4_6 : Bool := only 5 14 (Fast.row g5_4) 216 0x1122580 4 6
checked w4_4_6 : v4_4_6
def v4_5_6 : Bool := only 5 14 (Fast.row g5_4) 1128 0x11224b0 5 6
checked w4_5_6 : v4_5_6
def v4_6_4 : Bool := only 5 14 (Fast.row g5_4) 216 0x1122580 6 4
checked w4_6_4 : v4_6_4
def v4_6_5 : Bool := only 5 14 (Fast.row g5_4) 1128 0x11224b0 6 5
checked w4_6_5 : v4_6_5
theorem dead_g5_4 : Dead 5 14 (row g5_4) := by
  intro p hl hs
  obtain ⟨f, c, ⟨i, hi⟩, h0, h⟩ : ∃ (f : Fin 7 → ℝ) (c : ℝ), (∃ i, f i ≠ 0) ∧ ∑ i, f i = 0 ∧
      ∀ x : Fin 14, ∑ i : Fin 7, (1 - dist (p x) (p (![0, 1, 2, 3, 4, 5, 6] i)) ^ 2) * f i = c :=
    dependence hl _ (by decide)
  rw [Fin.sum_univ_seven] at h0
  have e0 := h 0
  rw [Fin.sum_univ_seven] at e0
  change (1 - dist (p 0) (p 0) ^ 2) * f 0 + (1 - dist (p 0) (p 1) ^ 2) * f 1 + (1 - dist (p 0) (p 2) ^ 2) * f 2 + (1 - dist (p 0) (p 3) ^ 2) * f 3 + (1 - dist (p 0) (p 4) ^ 2) * f 4 + (1 - dist (p 0) (p 5) ^ 2) * f 5 + (1 - dist (p 0) (p 6) ^ 2) * f 6 = c at e0
  rw [show dist (p 0) (p 0) ^ 2 = 0 from self_of p 0,
    show dist (p 0) (p 1) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 0) (p 2) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 0) (p 3) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 0) (p 4) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 0) (p 5) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 0) (p 6) ^ 2 = 1 from zero_of hl hs (by decide +kernel)] at e0
  have e1 := h 1
  rw [Fin.sum_univ_seven] at e1
  change (1 - dist (p 1) (p 0) ^ 2) * f 0 + (1 - dist (p 1) (p 1) ^ 2) * f 1 + (1 - dist (p 1) (p 2) ^ 2) * f 2 + (1 - dist (p 1) (p 3) ^ 2) * f 3 + (1 - dist (p 1) (p 4) ^ 2) * f 4 + (1 - dist (p 1) (p 5) ^ 2) * f 5 + (1 - dist (p 1) (p 6) ^ 2) * f 6 = c at e1
  rw [show dist (p 1) (p 0) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 1) (p 1) ^ 2 = 0 from self_of p 1,
    show dist (p 1) (p 2) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 1) (p 3) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 1) (p 4) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 1) (p 5) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 1) (p 6) ^ 2 = 1 from zero_of hl hs (by decide +kernel)] at e1
  have e2 := h 2
  rw [Fin.sum_univ_seven] at e2
  change (1 - dist (p 2) (p 0) ^ 2) * f 0 + (1 - dist (p 2) (p 1) ^ 2) * f 1 + (1 - dist (p 2) (p 2) ^ 2) * f 2 + (1 - dist (p 2) (p 3) ^ 2) * f 3 + (1 - dist (p 2) (p 4) ^ 2) * f 4 + (1 - dist (p 2) (p 5) ^ 2) * f 5 + (1 - dist (p 2) (p 6) ^ 2) * f 6 = c at e2
  rw [show dist (p 2) (p 0) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 2) (p 1) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 2) (p 2) ^ 2 = 0 from self_of p 2,
    show dist (p 2) (p 3) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 2) (p 4) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 2) (p 5) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 2) (p 6) ^ 2 = 1 from zero_of hl hs (by decide +kernel)] at e2
  have e3 := h 3
  rw [Fin.sum_univ_seven] at e3
  change (1 - dist (p 3) (p 0) ^ 2) * f 0 + (1 - dist (p 3) (p 1) ^ 2) * f 1 + (1 - dist (p 3) (p 2) ^ 2) * f 2 + (1 - dist (p 3) (p 3) ^ 2) * f 3 + (1 - dist (p 3) (p 4) ^ 2) * f 4 + (1 - dist (p 3) (p 5) ^ 2) * f 5 + (1 - dist (p 3) (p 6) ^ 2) * f 6 = c at e3
  rw [show dist (p 3) (p 0) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 3) (p 1) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 3) (p 2) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 3) (p 3) ^ 2 = 0 from self_of p 3,
    show dist (p 3) (p 4) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 3) (p 5) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 3) (p 6) ^ 2 = 1 from zero_of hl hs (by decide +kernel)] at e3
  have e4 := h 4
  rw [Fin.sum_univ_seven] at e4
  change (1 - dist (p 4) (p 0) ^ 2) * f 0 + (1 - dist (p 4) (p 1) ^ 2) * f 1 + (1 - dist (p 4) (p 2) ^ 2) * f 2 + (1 - dist (p 4) (p 3) ^ 2) * f 3 + (1 - dist (p 4) (p 4) ^ 2) * f 4 + (1 - dist (p 4) (p 5) ^ 2) * f 5 + (1 - dist (p 4) (p 6) ^ 2) * f 6 = c at e4
  rw [show dist (p 4) (p 0) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 4) (p 1) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 4) (p 2) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 4) (p 3) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 4) (p 4) ^ 2 = 0 from self_of p 4,
    show dist (p 4) (p 5) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 4) (p 6) ^ 2 = 2 from unit_of hl hs w4_4_6] at e4
  have e5 := h 5
  rw [Fin.sum_univ_seven] at e5
  change (1 - dist (p 5) (p 0) ^ 2) * f 0 + (1 - dist (p 5) (p 1) ^ 2) * f 1 + (1 - dist (p 5) (p 2) ^ 2) * f 2 + (1 - dist (p 5) (p 3) ^ 2) * f 3 + (1 - dist (p 5) (p 4) ^ 2) * f 4 + (1 - dist (p 5) (p 5) ^ 2) * f 5 + (1 - dist (p 5) (p 6) ^ 2) * f 6 = c at e5
  rw [show dist (p 5) (p 0) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 5) (p 1) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 5) (p 2) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 5) (p 3) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 5) (p 4) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 5) (p 5) ^ 2 = 0 from self_of p 5,
    show dist (p 5) (p 6) ^ 2 = 2 from unit_of hl hs w4_5_6] at e5
  have e6 := h 6
  rw [Fin.sum_univ_seven] at e6
  change (1 - dist (p 6) (p 0) ^ 2) * f 0 + (1 - dist (p 6) (p 1) ^ 2) * f 1 + (1 - dist (p 6) (p 2) ^ 2) * f 2 + (1 - dist (p 6) (p 3) ^ 2) * f 3 + (1 - dist (p 6) (p 4) ^ 2) * f 4 + (1 - dist (p 6) (p 5) ^ 2) * f 5 + (1 - dist (p 6) (p 6) ^ 2) * f 6 = c at e6
  rw [show dist (p 6) (p 0) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 6) (p 1) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 6) (p 2) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 6) (p 3) ^ 2 = 1 from zero_of hl hs (by decide +kernel),
    show dist (p 6) (p 4) ^ 2 = 2 from unit_of hl hs w4_6_4,
    show dist (p 6) (p 5) ^ 2 = 2 from unit_of hl hs w4_6_5,
    show dist (p 6) (p 6) ^ 2 = 0 from self_of p 6] at e6
  have a0 : f 0 = 0 := by linarith
  have a1 : f 1 = 0 := by linarith
  have a2 : f 2 = 0 := by linarith
  have a3 : f 3 = 0 := by linarith
  have a4 : f 4 = 0 := by linarith
  have a5 : f 5 = 0 := by linarith
  have a6 : f 6 = 0 := by linarith
  apply hi; fin_cases i
  exacts [a0, a1, a2, a3, a4, a5, a6]

end ContactProofs.Enum
