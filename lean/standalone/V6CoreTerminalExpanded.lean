/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import Lean

/-! Core-only finite data certificate for Paper A V6. No Mathlib or project imports.
The graph bytes, permutations, incidence and adjacency definitions are from
V6TerminalData.lean at a4b1761ebf15663f244cca2cf141202d8054c5a4.
The list-based predicates below express the finite counts directly. These
are not proofs of the external generator completeness or Euclidean bounds. -/
namespace PaperA.V6.Core

def terminalBytes (s : Fin 3) : Array Nat :=
  (#[#[0, 0, 0, 0, 0, 0, 56, 4, 36, 16, 36, 34, 16, 20, 8, 40, 24, 34, 24, 16, 5, 20, 0, 10, 48, 9, 48, 9, 1, 3, 16, 32, 38, 3, 0], #[52, 17, 2, 1, 0, 16, 8, 1, 0, 2, 0, 4, 0, 2, 24, 1, 2, 32, 16, 20, 1, 16, 40, 3, 4, 16, 4, 38, 0, 8, 26, 4, 2, 40, 40, 1, 12, 5, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 9, 24, 12, 37, 4, 10, 17, 4, 21, 0, 19, 16, 0, 56, 0, 1, 12, 0, 0, 35, 0, 4, 8, 24, 3, 1, 10, 1, 0, 6, 32, 8, 32]] : Array (Array Nat)).getD s.val #[]

def terminalPermutation (s : Fin 3) : Array Nat :=
  (#[#[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 16, 17, 10, 15, 19, 11, 14, 18, 12, 13, 20], #[4, 5, 6, 7, 8, 9, 10, 11, 12, 1, 2, 3, 13, 18, 19, 14, 16, 20, 15, 17, 21, 0], #[2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 12, 14, 16, 17, 21, 22, 18, 19, 20, 0, 1]] : Array (Array Nat)).getD s.val #[]

def terminalIncidence (s : Fin 3) : Array (Array Nat) :=
  (#[#[#[0, 0, 0, 0], #[0, 1, 1, 1], #[0, 2, 2, 2], #[1, 0, 2, 1], #[2, 1, 2, 0], #[1, 1, 0, 2], #[2, 0, 1, 2], #[1, 2, 1, 0], #[2, 2, 0, 1]], #[#[0, 0, 0, 0], #[0, 2, 1, 2], #[0, 1, 2, 1], #[1, 0, 1, 1], #[2, 0, 2, 2], #[1, 1, 0, 2], #[1, 2, 2, 0], #[2, 2, 0, 1], #[2, 1, 1, 0]], #[#[0, 0, 0, 0], #[1, 1, 0, 1], #[2, 2, 0, 2], #[1, 2, 1, 0], #[2, 1, 2, 0], #[0, 2, 2, 1], #[2, 0, 1, 1], #[1, 0, 2, 2], #[0, 1, 1, 2]]] : Array (Array (Array Nat))).getD s.val #[]

/-- The graph6 order is 21+s; bits are written in column-major triangle order. -/
def graph6Adj (s : Fin 3) (i j : Nat) : Bool :=
  if i = j ∨ 21 + s.val ≤ max i j then false else
    let k := (max i j) * ((max i j) - 1) / 2 + min i j
    let byte := ((terminalBytes s)[k / 6]?).getD 0
    byte.testBit (5 - k % 6)

def incidence (s : Fin 3) (p c : Nat) : Nat :=
  ((((terminalIncidence s)[p]?).getD #[])[c]?).getD 3

/-- In canonical order, 9 points, 4x3 lines, and s special centres.
Class indices less than s have a centre instead of a triangle. -/
def canonicalAdj (s : Fin 3) (i j : Nat) : Bool :=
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

def perm (s : Fin 3) (i : Nat) : Nat :=
  ((terminalPermutation s)[i]?).getD 23


set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

theorem terminal_permutation_range :
    ∀ (s : Fin 3) (i : Fin 23), i.val < 21 + s.val → perm s i.val < 21 + s.val := by
  decide +kernel

theorem terminal_permutation_inj :
    ∀ (s : Fin 3) (i j : Fin 23), i.val < 21 + s.val → j.val < 21 + s.val →
      perm s i.val = perm s j.val → i = j := by
  decide +kernel

theorem terminal_relabel :
    ∀ (s : Fin 3) (i j : Fin 23), i.val < 21 + s.val → j.val < 21 + s.val →
      graph6Adj s (perm s i.val) (perm s j.val) = canonicalAdj s i.val j.val := by
  decide +kernel

def lineSize (s : Fin 3) (c l : Nat) : Nat :=
  ((List.range 9).filter fun p => incidence s p c == l).length

def crossSize (s : Fin 3) (c c' l l' : Nat) : Nat :=
  ((List.range 9).filter fun p => (incidence s p c == l) && (incidence s p c' == l')).length

theorem terminal_lines_size :
    ∀ (s : Fin 3) (c : Fin 4) (l : Fin 3), lineSize s c.val l.val = 3 := by
  decide +kernel

theorem terminal_cross_class :
    ∀ (s : Fin 3) (c c' : Fin 4) (l l' : Fin 3), c ≠ c' →
      crossSize s c.val c'.val l.val l'.val = 1 := by
  decide +kernel

theorem terminal_classes :
    ∀ (s : Fin 3) (p : Fin 9) (c : Fin 4), incidence s p.val c.val < 3 := by
  decide +kernel

def directedEdges (s : Fin 3) : Nat :=
  ((List.range 23).map fun i => ((List.range 23).filter fun j => canonicalAdj s i j).length).sum

theorem terminal_edges : ∀ s : Fin 3, directedEdges s = 96 := by decide +kernel

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n+1, k+1 => choose n k + choose n (k+1)

theorem terminal_attachment_count : choose 9 5 + choose 13 5 + choose 17 5 = 7601 := by
  decide +kernel

theorem d10_attachment_forced {s x y : Nat}
    (hs : s ≤ 2) (hx : x ≤ s) (hy : y ≤ 5-x)
    (hc : (4-s)*y = 3*(4-s)*(3-x)) : s = 2 ∧ x = 2 ∧ y = 3 := by
  have hs' : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  rcases hs' with h | h | h <;> subst s <;> omega

theorem d10_triangle_difference {T r : Nat} (hr : 0 < r) (hrT : r ≤ T) :
    T - 0 ≠ T - r := by omega

#print axioms terminal_permutation_range
#print axioms terminal_permutation_inj
#print axioms terminal_relabel
#print axioms terminal_lines_size
#print axioms terminal_cross_class
#print axioms terminal_classes
#print axioms terminal_edges
#print axioms terminal_attachment_count
#print axioms d10_attachment_forced
#print axioms d10_triangle_difference

def degree (s : Fin 3) (v : Nat) : Nat :=
  ((List.range (21+s.val)).filter fun i => canonicalAdj s v i).length

def eligibleCount (s : Fin 3) : Nat :=
  ((List.range (21+s.val)).filter fun i => degree s i <= 4).length

theorem terminal_point_degree :
    ∀ (s : Fin 3) (p : Fin 9), degree s p.val = 4 := by decide +kernel

theorem terminal_special_degree :
    ∀ (s : Fin 3) (c : Fin 4) (l : Fin 3), c.val < s.val →
      degree s (9 + 3*c.val + l.val) = 4 := by decide +kernel

theorem terminal_ordinary_degree :
    ∀ (s : Fin 3) (c : Fin 4) (l : Fin 3), s.val ≤ c.val →
      degree s (9 + 3*c.val + l.val) = 5 := by decide +kernel

theorem terminal_centre_degree :
    ∀ (s : Fin 3) (c : Fin 2), c.val < s.val →
      degree s (21 + c.val) = 3 := by decide +kernel

theorem terminal_eligible_count :
    ∀ s : Fin 3, eligibleCount s = 9+4*s.val := by decide +kernel

def ordinaryLinesAt (s : Fin 3) (p : Nat) : Nat :=
  ((List.range 12).filter fun i => (s.val ≤ i/3) &&
    canonicalAdj s p (9+i)).length

theorem terminal_point_ordinary_lines :
    ∀ (s : Fin 3) (p : Fin 9), ordinaryLinesAt s p.val = 4-s.val := by decide +kernel

theorem terminal_point_centre_indep :
    ∀ (i j : Fin 23), (i.val < 9 ∨ 21 ≤ i.val) →
      (j.val < 9 ∨ 21 ≤ j.val) →
      canonicalAdj (2 : Fin 3) i.val j.val = false := by decide +kernel

theorem terminal_ordinary_triangle :
    ∀ (s : Fin 3) (c : Fin 4), s.val ≤ c.val →
      canonicalAdj s (9+3*c.val) (10+3*c.val) = true ∧
      canonicalAdj s (10+3*c.val) (11+3*c.val) = true ∧
      canonicalAdj s (9+3*c.val) (11+3*c.val) = true := by decide +kernel

#print axioms terminal_point_degree
#print axioms terminal_special_degree
#print axioms terminal_ordinary_degree
#print axioms terminal_centre_degree
#print axioms terminal_eligible_count
#print axioms terminal_point_ordinary_lines
#print axioms terminal_point_centre_indep
#print axioms terminal_ordinary_triangle

end PaperA.V6.Core
