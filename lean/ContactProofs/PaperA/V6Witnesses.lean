/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Counting
import ContactProofs.PaperA.Scaled

/-! Explicit attaining configurations in d9 and d10.
The vectors are integers in units 1/(2√2) and 1/(13√2).
The finite checks use kernel evaluation. -/

open Finset
namespace ContactProofs.PaperA.V6

def rows9 (i : Fin 22) (k : Fin 9) : ℤ :=
  if i.val < 18 then
    if k.val = i.val / 2 then (if i.val % 2 = 0 then 2 else -2) else 0
  else
    if k.val = 8 then 0 else if k.val = i.val - 18 then -1 else 1

def rows10 (i : Fin 24) (k : Fin 10) : ℤ :=
  if i.val < 20 then
    if k.val = i.val / 2 then (if i.val % 2 = 0 then 13 else -13) else 0
  else
    if k.val = 4 + (i.val - 20) then 1 else if k.val = i.val - 20 then -6 else 6

def sq9 (i j : Fin 22) : ℤ := ∑ k : Fin 9, (rows9 i k - rows9 j k)^2
def sq10 (i j : Fin 24) : ℤ := ∑ k : Fin 10, (rows10 i k - rows10 j k)^2

def count9 : ℕ := (∑ i : Fin 22, ∑ j : Fin 22, if sq9 i j = 8 then 1 else 0) / 2
def count10 : ℕ := (∑ i : Fin 24, ∑ j : Fin 24, if sq10 i j = 338 then 1 else 0) / 2

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem spacing9 : ∀ i j : Fin 22, i ≠ j → 8 ≤ sq9 i j := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem spacing10 : ∀ i j : Fin 24, i ≠ j → 338 ≤ sq10 i j := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem count9_exact : count9 = 182 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem count10_exact : count10 = 222 := by decide +kernel

open Classical
noncomputable section

def point9 (i : Fin 22) : E 9 := site fun k => (rows9 i k : ℝ) / 2
def point10 (i : Fin 24) : E 10 := site fun k => (rows10 i k : ℝ) / 13

theorem distance9 (i j : Fin 22) :
    dist (point9 i) (point9 j)^2 = (sq9 i j : ℝ) / 8 := by
  unfold point9 sq9
  rw [site_dist_sq]
  push_cast
  rw [sum_div, sum_div]
  apply sum_congr rfl
  intro k _
  ring

theorem distance10 (i j : Fin 24) :
    dist (point10 i) (point10 j)^2 = (sq10 i j : ℝ) / 338 := by
  unfold point10 sq10
  rw [site_dist_sq]
  push_cast
  rw [sum_div, sum_div]
  apply sum_congr rfl
  intro k _
  ring

theorem sep9 (i j : Fin 22) (hne : i ≠ j) : 1 ≤ dist (point9 i) (point9 j) := by
  rw [sep_sq, distance9]
  have h : (8 : ℝ) ≤ sq9 i j := by exact_mod_cast spacing9 i j hne
  linarith

theorem sep10 (i j : Fin 24) (hne : i ≠ j) : 1 ≤ dist (point10 i) (point10 j) := by
  rw [sep_sq, distance10]
  have h : (338 : ℝ) ≤ sq10 i j := by exact_mod_cast spacing10 i j hne
  linarith

theorem contact9 (i j : Fin 22) : dist (point9 i) (point9 j) = 1 ↔ sq9 i j = 8 := by
  rw [contact_sq, distance9, div_eq_iff (by norm_num : (8 : ℝ) ≠ 0), one_mul]
  norm_cast

theorem contact10 (i j : Fin 24) : dist (point10 i) (point10 j) = 1 ↔ sq10 i j = 338 := by
  rw [contact_sq, distance10, div_eq_iff (by norm_num : (338 : ℝ) ≠ 0), one_mul]
  norm_cast

theorem lower9 : 182 ∈ contactCounts 9 22 := by
  have h := image_packing (p := point9) sep9
  refine ⟨univ.image point9, ?_, h.2, ?_⟩
  · rw [card_image_of_injective _ h.1, card_univ, Fintype.card_fin]
  · rw [contacts_image h.1, ← count9_exact]
    simp only [contact9, count9]

theorem lower10 : 222 ∈ contactCounts 10 24 := by
  have h := image_packing (p := point10) sep10
  refine ⟨univ.image point10, ?_, h.2, ?_⟩
  · rw [card_image_of_injective _ h.1, card_univ, Fintype.card_fin]
  · rw [contacts_image h.1, ← count10_exact]
    simp only [contact10, count10]

#print axioms spacing9
#print axioms spacing10
#print axioms count9_exact
#print axioms count10_exact
#print axioms lower9
#print axioms lower10
end
end ContactProofs.PaperA.V6
