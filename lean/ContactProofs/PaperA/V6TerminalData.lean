/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Statements

/-! Finite terminal data for the d=9,10 proof supplement.
Source: proofs/d9-d10/reference/l11 (also regenerated/l11).
This checks terminal records, not completeness of the enumeration.
-/
open Finset
namespace ContactProofs.PaperA.V6

def terminalBytes : Fin 3 → Array ℕ :=
  ![#[0, 0, 0, 0, 0, 0, 56, 4, 36, 16, 36, 34, 16, 20, 8, 40, 24, 34, 24, 16, 5, 20, 0, 10, 48, 9, 48, 9, 1, 3, 16, 32, 38, 3, 0], #[52, 17, 2, 1, 0, 16, 8, 1, 0, 2, 0, 4, 0, 2, 24, 1, 2, 32, 16, 20, 1, 16, 40, 3, 4, 16, 4, 38, 0, 8, 26, 4, 2, 40, 40, 1, 12, 5, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 9, 24, 12, 37, 4, 10, 17, 4, 21, 0, 19, 16, 0, 56, 0, 1, 12, 0, 0, 35, 0, 4, 8, 24, 3, 1, 10, 1, 0, 6, 32, 8, 32]]

def terminalPermutation : Fin 3 → Array ℕ :=
  ![#[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 17, 10, 15, 19, 11, 14, 18, 12, 13, 20], #[4, 5, 6, 7, 8, 9, 10, 11, 12, 1, 2, 3, 13, 18, 19, 14, 16, 20, 15, 17, 21, 0], #[2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 12, 14, 16, 17, 21, 22, 18, 19, 20, 0, 1]]

def terminalIncidence : Fin 3 → Array (Array ℕ) :=
  ![#[#[0, 0, 0, 0], #[0, 1, 1, 1], #[0, 2, 2, 2], #[1, 0, 2, 1], #[2, 1, 2, 0], #[1, 1, 0, 2], #[2, 0, 1, 2], #[1, 2, 1, 0], #[2, 2, 0, 1]], #[#[0, 0, 0, 0], #[0, 2, 1, 2], #[0, 1, 2, 1], #[1, 0, 1, 1], #[2, 0, 2, 2], #[1, 1, 0, 2], #[1, 2, 2, 0], #[2, 2, 0, 1], #[2, 1, 1, 0]], #[#[0, 0, 0, 0], #[1, 1, 0, 1], #[2, 2, 0, 2], #[1, 2, 1, 0], #[2, 1, 2, 0], #[0, 2, 2, 1], #[2, 0, 1, 1], #[1, 0, 2, 2], #[0, 1, 1, 2]]]

/-- The graph6 order is 21+s; bits are written in column-major triangle order. -/
def graph6Adj (s : Fin 3) (i j : ℕ) : Bool :=
  if i = j ∨ 21 + s.val ≤ max i j then false else
    let k := (max i j) * ((max i j) - 1) / 2 + min i j
    let byte := ((terminalBytes s)[k / 6]?).getD 0
    byte.testBit (5 - k % 6)

def incidence (s : Fin 3) (p c : ℕ) : ℕ :=
  ((((terminalIncidence s)[p]?).getD #[])[c]?).getD 3

/-- In canonical order, 9 points, 4x3 lines, and s special centres.
Class indices less than s have a centre instead of a triangle. -/
def canonicalAdj (s : Fin 3) (i j : ℕ) : Bool :=
  let p := min i j
  let q := max i j
  if p = q ∨ 21 + s.val ≤ q then false else
  if p < 9 then
    if 9 ≤ q ∧ q < 21 then
      decide (incidence s p ((q-9)/3) = (q-9)%3)
    else false
  else if q < 21 then
    decide ((p-9)/3 = (q-9)/3 ∧ s.val ≤ (p-9)/3)
  else
    decide (p < 21 ∧ (p-9)/3 = q-21 ∧ (p-9)/3 < s.val)

def perm (s : Fin 3) (i : ℕ) : ℕ :=
  ((terminalPermutation s)[i]?).getD 23

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem terminal_permutation_range :
    ∀ (s : Fin 3) (i : Fin 23), i.val < 21 + s.val → perm s i.val < 21 + s.val := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem terminal_permutation_inj :
    ∀ (s : Fin 3) (i j : Fin 23), i.val < 21 + s.val → j.val < 21 + s.val →
      perm s i.val = perm s j.val → i = j := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem terminal_relabel :
    ∀ (s : Fin 3) (i j : Fin 23), i.val < 21 + s.val → j.val < 21 + s.val →
      graph6Adj s (perm s i.val) (perm s j.val) = canonicalAdj s i.val j.val := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem terminal_lines_size :
    ∀ (s : Fin 3) (c : Fin 4) (l : Fin 3),
      (univ.filter (fun p : Fin 9 => incidence s p.val c.val = l.val)).card = 3 := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem terminal_cross_class :
    ∀ (s : Fin 3) (c c' : Fin 4) (l l' : Fin 3), c ≠ c' →
      (univ.filter (fun p : Fin 9 => incidence s p.val c.val = l.val ∧
        incidence s p.val c'.val = l'.val)).card = 1 := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem terminal_classes :
    ∀ (s : Fin 3) (p : Fin 9) (c : Fin 4), incidence s p.val c.val < 3 := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem terminal_edges :
    ∀ s : Fin 3,
      (univ.filter (fun ij : Fin 23 × Fin 23 =>
        canonicalAdj s ij.1.val ij.2.val = true)).card = 96 := by
  decide +kernel

/-- Numbers of choices of 5 attachment vertices of degree ≤4, by special class count. -/
theorem terminal_attachment_count :
    (9 : ℕ).choose 5 + (13 : ℕ).choose 5 + (17 : ℕ).choose 5 = 7601 := by
  decide +kernel

#print axioms terminal_relabel
#print axioms terminal_lines_size
#print axioms terminal_cross_class
#print axioms terminal_edges
#print axioms terminal_attachment_count
end ContactProofs.PaperA.V6
