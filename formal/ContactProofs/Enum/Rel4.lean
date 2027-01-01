/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.Ranks

/-! # The last graph with twelve labels in dimension four

Each relation is a vanishing determinant of six points and a row of ones. -/

open Finset
namespace ContactProofs.Enum
open Next

variable {n : ℕ}

/-- A triangle, a point `U` missing only `T`, and two points touching all four. -/
theorem rel_side {p : Fin n → E 4} (hl : Layout p) {Q P R S T U : Fin n} {wa wp : ℝ}
    (hJ : Function.Injective ![Q, P, R, S, T, U])
    (hQP : dist (p Q) (p P) ^ 2 = 1 + wp)
    (hQR : dist (p Q) (p R) ^ 2 = 1)
    (hQS : dist (p Q) (p S) ^ 2 = 1)
    (hQT : dist (p Q) (p T) ^ 2 = 1)
    (hQU : dist (p Q) (p U) ^ 2 = 1)
    (hPR : dist (p P) (p R) ^ 2 = 1)
    (hPS : dist (p P) (p S) ^ 2 = 1)
    (hPT : dist (p P) (p T) ^ 2 = 1)
    (hPU : dist (p P) (p U) ^ 2 = 1)
    (hRS : dist (p R) (p S) ^ 2 = 1)
    (hRT : dist (p R) (p T) ^ 2 = 1)
    (hRU : dist (p R) (p U) ^ 2 = 1)
    (hST : dist (p S) (p T) ^ 2 = 1)
    (hSU : dist (p S) (p U) ^ 2 = 1)
    (hTU : dist (p T) (p U) ^ 2 = 1 + wa)
    : -2*wa^2*wp^2 + 2*wa^2*wp + 4*wa^2 + 2*wa*wp^2 - 2*wa + 4*wp^2 - 2*wp - 6 = 0 := by
  obtain ⟨f, c, ⟨i, hi⟩, h0, h⟩ : ∃ (f : Fin 6 → ℝ) (c : ℝ), (∃ i, f i ≠ 0) ∧ ∑ i, f i = 0 ∧
      ∀ x : Fin n, ∑ i : Fin 6, (1 - dist (p x) (p (![Q, P, R, S, T, U] i)) ^ 2) * f i = c :=
    dependence hl _ hJ
  rw [Fin.sum_univ_six] at h0
  have e0 := h Q
  rw [Fin.sum_univ_six] at e0
  change (1 - dist (p Q) (p Q) ^ 2) * f 0 + (1 - dist (p Q) (p P) ^ 2) * f 1 + (1 - dist (p Q) (p R) ^ 2) * f 2 + (1 - dist (p Q) (p S) ^ 2) * f 3 + (1 - dist (p Q) (p T) ^ 2) * f 4 + (1 - dist (p Q) (p U) ^ 2) * f 5 = c at e0
  rw [self_of p Q, hQP, hQR, hQS, hQT, hQU] at e0
  have e1 := h P
  rw [Fin.sum_univ_six] at e1
  change (1 - dist (p P) (p Q) ^ 2) * f 0 + (1 - dist (p P) (p P) ^ 2) * f 1 + (1 - dist (p P) (p R) ^ 2) * f 2 + (1 - dist (p P) (p S) ^ 2) * f 3 + (1 - dist (p P) (p T) ^ 2) * f 4 + (1 - dist (p P) (p U) ^ 2) * f 5 = c at e1
  rw [show dist (p P) (p Q) ^ 2 = 1 + wp from (by rw [dist_comm, hQP]), self_of p P, hPR, hPS, hPT, hPU] at e1
  have e2 := h R
  rw [Fin.sum_univ_six] at e2
  change (1 - dist (p R) (p Q) ^ 2) * f 0 + (1 - dist (p R) (p P) ^ 2) * f 1 + (1 - dist (p R) (p R) ^ 2) * f 2 + (1 - dist (p R) (p S) ^ 2) * f 3 + (1 - dist (p R) (p T) ^ 2) * f 4 + (1 - dist (p R) (p U) ^ 2) * f 5 = c at e2
  rw [show dist (p R) (p Q) ^ 2 = 1 from (by rw [dist_comm, hQR]), show dist (p R) (p P) ^ 2 = 1 from (by rw [dist_comm, hPR]), self_of p R, hRS, hRT, hRU] at e2
  have e3 := h S
  rw [Fin.sum_univ_six] at e3
  change (1 - dist (p S) (p Q) ^ 2) * f 0 + (1 - dist (p S) (p P) ^ 2) * f 1 + (1 - dist (p S) (p R) ^ 2) * f 2 + (1 - dist (p S) (p S) ^ 2) * f 3 + (1 - dist (p S) (p T) ^ 2) * f 4 + (1 - dist (p S) (p U) ^ 2) * f 5 = c at e3
  rw [show dist (p S) (p Q) ^ 2 = 1 from (by rw [dist_comm, hQS]), show dist (p S) (p P) ^ 2 = 1 from (by rw [dist_comm, hPS]), show dist (p S) (p R) ^ 2 = 1 from (by rw [dist_comm, hRS]), self_of p S, hST, hSU] at e3
  have e4 := h T
  rw [Fin.sum_univ_six] at e4
  change (1 - dist (p T) (p Q) ^ 2) * f 0 + (1 - dist (p T) (p P) ^ 2) * f 1 + (1 - dist (p T) (p R) ^ 2) * f 2 + (1 - dist (p T) (p S) ^ 2) * f 3 + (1 - dist (p T) (p T) ^ 2) * f 4 + (1 - dist (p T) (p U) ^ 2) * f 5 = c at e4
  rw [show dist (p T) (p Q) ^ 2 = 1 from (by rw [dist_comm, hQT]), show dist (p T) (p P) ^ 2 = 1 from (by rw [dist_comm, hPT]), show dist (p T) (p R) ^ 2 = 1 from (by rw [dist_comm, hRT]), show dist (p T) (p S) ^ 2 = 1 from (by rw [dist_comm, hST]), self_of p T, hTU] at e4
  have e5 := h U
  rw [Fin.sum_univ_six] at e5
  change (1 - dist (p U) (p Q) ^ 2) * f 0 + (1 - dist (p U) (p P) ^ 2) * f 1 + (1 - dist (p U) (p R) ^ 2) * f 2 + (1 - dist (p U) (p S) ^ 2) * f 3 + (1 - dist (p U) (p T) ^ 2) * f 4 + (1 - dist (p U) (p U) ^ 2) * f 5 = c at e5
  rw [show dist (p U) (p Q) ^ 2 = 1 from (by rw [dist_comm, hQU]), show dist (p U) (p P) ^ 2 = 1 from (by rw [dist_comm, hPU]), show dist (p U) (p R) ^ 2 = 1 from (by rw [dist_comm, hRU]), show dist (p U) (p S) ^ 2 = 1 from (by rw [dist_comm, hSU]), show dist (p U) (p T) ^ 2 = 1 + wa from (by rw [dist_comm, hTU]), self_of p U] at e5
  have a0 : (-2*wa^2*wp^2 + 2*wa^2*wp + 4*wa^2 + 2*wa*wp^2 - 2*wa + 4*wp^2 - 2*wp - 6) * f 0 = 0 := by
    linear_combination (wa^2*wp + wa^2 - wp - 1) * h0 + (3*wa^2 - 2*wa - 5) * e0 + (2*wa^2*wp - wa^2 - 2*wa*wp - 4*wp + 1) * e1 + (-wa^2*wp - wa^2 + wp + 1) * e2 + (-wa^2*wp - wa^2 + wp + 1) * e3 + (wa*wp + wa + wp + 1) * e4 + (wa*wp + wa + wp + 1) * e5
  have a1 : (-2*wa^2*wp^2 + 2*wa^2*wp + 4*wa^2 + 2*wa*wp^2 - 2*wa + 4*wp^2 - 2*wp - 6) * f 1 = 0 := by
    linear_combination (wa^2*wp + wa^2 - wp - 1) * h0 + (2*wa^2*wp - wa^2 - 2*wa*wp - 4*wp + 1) * e0 + (3*wa^2 - 2*wa - 5) * e1 + (-wa^2*wp - wa^2 + wp + 1) * e2 + (-wa^2*wp - wa^2 + wp + 1) * e3 + (wa*wp + wa + wp + 1) * e4 + (wa*wp + wa + wp + 1) * e5
  have a2 : (-2*wa^2*wp^2 + 2*wa^2*wp + 4*wa^2 + 2*wa*wp^2 - 2*wa + 4*wp^2 - 2*wp - 6) * f 2 = 0 := by
    linear_combination (-wa^2*wp^2 + wa^2 + wp^2 - 1) * h0 + (-wa^2*wp - wa^2 + wp + 1) * e0 + (-wa^2*wp - wa^2 + wp + 1) * e1 + (-wa^2*wp^2 + 2*wa^2*wp + 3*wa^2 + 2*wa*wp^2 - 2*wa + 3*wp^2 - 2*wp - 5) * e2 + (wa^2*wp^2 - wa^2 - wp^2 + 1) * e3 + (-wa*wp^2 + wa - wp^2 + 1) * e4 + (-wa*wp^2 + wa - wp^2 + 1) * e5
  have a3 : (-2*wa^2*wp^2 + 2*wa^2*wp + 4*wa^2 + 2*wa*wp^2 - 2*wa + 4*wp^2 - 2*wp - 6) * f 3 = 0 := by
    linear_combination (-wa^2*wp^2 + wa^2 + wp^2 - 1) * h0 + (-wa^2*wp - wa^2 + wp + 1) * e0 + (-wa^2*wp - wa^2 + wp + 1) * e1 + (wa^2*wp^2 - wa^2 - wp^2 + 1) * e2 + (-wa^2*wp^2 + 2*wa^2*wp + 3*wa^2 + 2*wa*wp^2 - 2*wa + 3*wp^2 - 2*wp - 5) * e3 + (-wa*wp^2 + wa - wp^2 + 1) * e4 + (-wa*wp^2 + wa - wp^2 + 1) * e5
  have a4 : (-2*wa^2*wp^2 + 2*wa^2*wp + 4*wa^2 + 2*wa*wp^2 - 2*wa + 4*wp^2 - 2*wp - 6) * f 4 = 0 := by
    linear_combination (wa*wp^2 - wa + wp^2 - 1) * h0 + (wa*wp + wa + wp + 1) * e0 + (wa*wp + wa + wp + 1) * e1 + (-wa*wp^2 + wa - wp^2 + 1) * e2 + (-wa*wp^2 + wa - wp^2 + 1) * e3 + (3*wp^2 - 2*wp - 5) * e4 + (2*wa*wp^2 - 2*wa*wp - 4*wa - wp^2 + 1) * e5
  have a5 : (-2*wa^2*wp^2 + 2*wa^2*wp + 4*wa^2 + 2*wa*wp^2 - 2*wa + 4*wp^2 - 2*wp - 6) * f 5 = 0 := by
    linear_combination (wa*wp^2 - wa + wp^2 - 1) * h0 + (wa*wp + wa + wp + 1) * e0 + (wa*wp + wa + wp + 1) * e1 + (-wa*wp^2 + wa - wp^2 + 1) * e2 + (-wa*wp^2 + wa - wp^2 + 1) * e3 + (2*wa*wp^2 - 2*wa*wp - 4*wa - wp^2 + 1) * e4 + (3*wp^2 - 2*wp - 5) * e5
  refine (mul_eq_zero.1 (?_ : _ * f i = 0)).resolve_right hi
  fin_cases i
  exacts [a0, a1, a2, a3, a4, a5]

/-- Two such points `U`, `V`. -/
theorem rel_apex {p : Fin n → E 4} (hl : Layout p) {Q P R S T U V : Fin n} {wa wb wp wu : ℝ}
    (hJ : Function.Injective ![Q, R, S, T, U, V])
    (hQR : dist (p Q) (p R) ^ 2 = 1)
    (hQS : dist (p Q) (p S) ^ 2 = 1)
    (hQT : dist (p Q) (p T) ^ 2 = 1)
    (hQU : dist (p Q) (p U) ^ 2 = 1)
    (hQV : dist (p Q) (p V) ^ 2 = 1)
    (hRS : dist (p R) (p S) ^ 2 = 1)
    (hRT : dist (p R) (p T) ^ 2 = 1)
    (hRU : dist (p R) (p U) ^ 2 = 1)
    (hRV : dist (p R) (p V) ^ 2 = 1)
    (hST : dist (p S) (p T) ^ 2 = 1)
    (hSU : dist (p S) (p U) ^ 2 = 1)
    (hSV : dist (p S) (p V) ^ 2 = 1 + wb)
    (hTU : dist (p T) (p U) ^ 2 = 1 + wa)
    (hTV : dist (p T) (p V) ^ 2 = 1)
    (hUV : dist (p U) (p V) ^ 2 = 1 + wu)
    (hPQ : dist (p P) (p Q) ^ 2 = 1 + wp)
    (hPR : dist (p P) (p R) ^ 2 = 1)
    (hPS : dist (p P) (p S) ^ 2 = 1)
    (hPT : dist (p P) (p T) ^ 2 = 1)
    (hPU : dist (p P) (p U) ^ 2 = 1)
    (hPV : dist (p P) (p V) ^ 2 = 1)
    : wa^2*wb*wp + wa^2*wb + wa^2*wp + wa^2 - wa*wp*wu - wa*wu - wb*wp - wb - wp*wu - wp - wu - 1 = 0 := by
  obtain ⟨f, c, ⟨i, hi⟩, h0, h⟩ : ∃ (f : Fin 6 → ℝ) (c : ℝ), (∃ i, f i ≠ 0) ∧ ∑ i, f i = 0 ∧
      ∀ x : Fin n, ∑ i : Fin 6, (1 - dist (p x) (p (![Q, R, S, T, U, V] i)) ^ 2) * f i = c :=
    dependence hl _ hJ
  rw [Fin.sum_univ_six] at h0
  have e0 := h Q
  rw [Fin.sum_univ_six] at e0
  change (1 - dist (p Q) (p Q) ^ 2) * f 0 + (1 - dist (p Q) (p R) ^ 2) * f 1 + (1 - dist (p Q) (p S) ^ 2) * f 2 + (1 - dist (p Q) (p T) ^ 2) * f 3 + (1 - dist (p Q) (p U) ^ 2) * f 4 + (1 - dist (p Q) (p V) ^ 2) * f 5 = c at e0
  rw [self_of p Q, hQR, hQS, hQT, hQU, hQV] at e0
  have e1 := h R
  rw [Fin.sum_univ_six] at e1
  change (1 - dist (p R) (p Q) ^ 2) * f 0 + (1 - dist (p R) (p R) ^ 2) * f 1 + (1 - dist (p R) (p S) ^ 2) * f 2 + (1 - dist (p R) (p T) ^ 2) * f 3 + (1 - dist (p R) (p U) ^ 2) * f 4 + (1 - dist (p R) (p V) ^ 2) * f 5 = c at e1
  rw [show dist (p R) (p Q) ^ 2 = 1 from (by rw [dist_comm, hQR]), self_of p R, hRS, hRT, hRU, hRV] at e1
  have e2 := h S
  rw [Fin.sum_univ_six] at e2
  change (1 - dist (p S) (p Q) ^ 2) * f 0 + (1 - dist (p S) (p R) ^ 2) * f 1 + (1 - dist (p S) (p S) ^ 2) * f 2 + (1 - dist (p S) (p T) ^ 2) * f 3 + (1 - dist (p S) (p U) ^ 2) * f 4 + (1 - dist (p S) (p V) ^ 2) * f 5 = c at e2
  rw [show dist (p S) (p Q) ^ 2 = 1 from (by rw [dist_comm, hQS]), show dist (p S) (p R) ^ 2 = 1 from (by rw [dist_comm, hRS]), self_of p S, hST, hSU, hSV] at e2
  have e3 := h T
  rw [Fin.sum_univ_six] at e3
  change (1 - dist (p T) (p Q) ^ 2) * f 0 + (1 - dist (p T) (p R) ^ 2) * f 1 + (1 - dist (p T) (p S) ^ 2) * f 2 + (1 - dist (p T) (p T) ^ 2) * f 3 + (1 - dist (p T) (p U) ^ 2) * f 4 + (1 - dist (p T) (p V) ^ 2) * f 5 = c at e3
  rw [show dist (p T) (p Q) ^ 2 = 1 from (by rw [dist_comm, hQT]), show dist (p T) (p R) ^ 2 = 1 from (by rw [dist_comm, hRT]), show dist (p T) (p S) ^ 2 = 1 from (by rw [dist_comm, hST]), self_of p T, hTU, hTV] at e3
  have e4 := h U
  rw [Fin.sum_univ_six] at e4
  change (1 - dist (p U) (p Q) ^ 2) * f 0 + (1 - dist (p U) (p R) ^ 2) * f 1 + (1 - dist (p U) (p S) ^ 2) * f 2 + (1 - dist (p U) (p T) ^ 2) * f 3 + (1 - dist (p U) (p U) ^ 2) * f 4 + (1 - dist (p U) (p V) ^ 2) * f 5 = c at e4
  rw [show dist (p U) (p Q) ^ 2 = 1 from (by rw [dist_comm, hQU]), show dist (p U) (p R) ^ 2 = 1 from (by rw [dist_comm, hRU]), show dist (p U) (p S) ^ 2 = 1 from (by rw [dist_comm, hSU]), show dist (p U) (p T) ^ 2 = 1 + wa from (by rw [dist_comm, hTU]), self_of p U, hUV] at e4
  have e5 := h P
  rw [Fin.sum_univ_six] at e5
  change (1 - dist (p P) (p Q) ^ 2) * f 0 + (1 - dist (p P) (p R) ^ 2) * f 1 + (1 - dist (p P) (p S) ^ 2) * f 2 + (1 - dist (p P) (p T) ^ 2) * f 3 + (1 - dist (p P) (p U) ^ 2) * f 4 + (1 - dist (p P) (p V) ^ 2) * f 5 = c at e5
  rw [hPQ, hPR, hPS, hPT, hPU, hPV] at e5
  have a0 : (wa^2*wb*wp + wa^2*wb + wa^2*wp + wa^2 - wa*wp*wu - wa*wu - wb*wp - wb - wp*wu - wp - wu - 1) * f 0 = 0 := by
    linear_combination (wa^2*wb + wa^2 - wa*wu - wb - wu - 1) * e0 + (-wa^2*wb - wa^2 + wa*wu + wb + wu + 1) * e5
  have a1 : (wa^2*wb*wp + wa^2*wb + wa^2*wp + wa^2 - wa*wp*wu - wa*wu - wb*wp - wb - wp*wu - wp - wu - 1) * f 1 = 0 := by
    linear_combination (-wa^2*wb*wp - wa^2*wp + wa*wp*wu + wb*wp + wp*wu + wp) * e0 + (wa^2*wb*wp + wa^2*wb + wa^2*wp + wa^2 - wa*wp*wu - wa*wu - wb*wp - wb - wp*wu - wp - wu - 1) * e1 + (-wa^2*wb - wa^2 + wa*wu + wb + wu + 1) * e5
  have a2 : (wa^2*wb*wp + wa^2*wb + wa^2*wp + wa^2 - wa*wp*wu - wa*wu - wb*wp - wb - wp*wu - wp - wu - 1) * f 2 = 0 := by
    linear_combination (wa^2*wb*wp + wa^2*wb - wb*wp - wb) * h0 + (wa^2*wb*wp - wa^2*wb - wa^2*wp - 2*wa*wb*wp + wa*wp*wu - 3*wb*wp + wb + wp*wu + wp) * e0 + (-wa^2*wb*wp - wa^2*wb + wb*wp + wb) * e1 + (wa^2*wp + wa^2 - wa*wp*wu - wa*wu - wp*wu - wp - wu - 1) * e2 + (wa*wb*wp + wa*wb + wb*wp + wb) * e3 + (wa*wb*wp + wa*wb + wb*wp + wb) * e4 + (2*wa^2*wb - wa^2 - 2*wa*wb + wa*wu - 4*wb + wu + 1) * e5
  have a3 : (wa^2*wb*wp + wa^2*wb + wa^2*wp + wa^2 - wa*wp*wu - wa*wu - wb*wp - wb - wp*wu - wp - wu - 1) * f 3 = 0 := by
    linear_combination (-wa*wp*wu - wa*wu) * h0 + (wa*wb*wp - 2*wa*wp*wu + wa*wp + wa*wu + wb*wp + wp*wu + wp) * e0 + (wa*wp*wu + wa*wu) * e1 + (wa*wp*wu + wa*wu) * e2 + (-wb*wp - wb - wp*wu - wp - wu - 1) * e3 + (-wa*wb*wp - wa*wb - wa*wp - wa) * e4 + (wa*wb - 3*wa*wu + wa + wb + wu + 1) * e5
  have a4 : (wa^2*wb*wp + wa^2*wb + wa^2*wp + wa^2 - wa*wp*wu - wa*wu - wb*wp - wb - wp*wu - wp - wu - 1) * f 4 = 0 := by
    linear_combination (-wp*wu - wu) * h0 + (wa*wb*wp + wa*wp + wb*wp - 3*wp*wu + wp + wu) * e0 + (wp*wu + wu) * e1 + (wp*wu + wu) * e2 + (-wa*wb*wp - wa*wb - wa*wp - wa + wp*wu + wu) * e3 + (-wb*wp - wb - wp - 1) * e4 + (wa*wb + wa + wb - 4*wu + 1) * e5
  have a5 : (wa^2*wb*wp + wa^2*wb + wa^2*wp + wa^2 - wa*wp*wu - wa*wu - wb*wp - wb - wp*wu - wp - wu - 1) * f 5 = 0 := by
    linear_combination (wa^2*wp + wa^2 - wp - 1) * h0 + (2*wa^2*wp - wa^2 - 2*wa*wp - 4*wp + 1) * e0 + (-wa^2*wp - wa^2 + wp + 1) * e1 + (-wa^2*wp - wa^2 + wp + 1) * e2 + (wa*wp + wa + wp + 1) * e3 + (wa*wp + wa + wp + 1) * e4 + (3*wa^2 - 2*wa - 5) * e5
  refine (mul_eq_zero.1 (?_ : _ * f i = 0)).resolve_right hi
  fin_cases i
  exacts [a0, a1, a2, a3, a4, a5]

/-- Three points `U`, `V`, `Z` with equal weights. -/
theorem rel_three {p : Fin n → E 4} (hl : Layout p) {Q P D U V Z : Fin n} {wp wq wu : ℝ}
    (hJ : Function.Injective ![Q, P, D, U, V, Z])
    (hQP : dist (p Q) (p P) ^ 2 = 1 + wp)
    (hQD : dist (p Q) (p D) ^ 2 = 1 + wq)
    (hQU : dist (p Q) (p U) ^ 2 = 1)
    (hQV : dist (p Q) (p V) ^ 2 = 1)
    (hQZ : dist (p Q) (p Z) ^ 2 = 1)
    (hPD : dist (p P) (p D) ^ 2 = 1)
    (hPU : dist (p P) (p U) ^ 2 = 1)
    (hPV : dist (p P) (p V) ^ 2 = 1)
    (hPZ : dist (p P) (p Z) ^ 2 = 1)
    (hDU : dist (p D) (p U) ^ 2 = 1)
    (hDV : dist (p D) (p V) ^ 2 = 1)
    (hDZ : dist (p D) (p Z) ^ 2 = 1)
    (hUV : dist (p U) (p V) ^ 2 = 1 + wu)
    (hUZ : dist (p U) (p Z) ^ 2 = 1 + wu)
    (hVZ : dist (p V) (p Z) ^ 2 = 1 + wu)
    : -2*wp^2*wu^2 + 2*wp^2*wu + 4*wp^2 + 4*wp*wq*wu^2 + 2*wp*wq*wu - 2*wp*wq + 4*wp*wu^2 + 2*wp*wu - 2*wp - 2*wq^2*wu^2 + 2*wq^2*wu + 4*wq^2 + 4*wq*wu^2 + 2*wq*wu - 2*wq + 6*wu^2 - 6 = 0 := by
  obtain ⟨f, c, ⟨i, hi⟩, h0, h⟩ : ∃ (f : Fin 6 → ℝ) (c : ℝ), (∃ i, f i ≠ 0) ∧ ∑ i, f i = 0 ∧
      ∀ x : Fin n, ∑ i : Fin 6, (1 - dist (p x) (p (![Q, P, D, U, V, Z] i)) ^ 2) * f i = c :=
    dependence hl _ hJ
  rw [Fin.sum_univ_six] at h0
  have e0 := h Q
  rw [Fin.sum_univ_six] at e0
  change (1 - dist (p Q) (p Q) ^ 2) * f 0 + (1 - dist (p Q) (p P) ^ 2) * f 1 + (1 - dist (p Q) (p D) ^ 2) * f 2 + (1 - dist (p Q) (p U) ^ 2) * f 3 + (1 - dist (p Q) (p V) ^ 2) * f 4 + (1 - dist (p Q) (p Z) ^ 2) * f 5 = c at e0
  rw [self_of p Q, hQP, hQD, hQU, hQV, hQZ] at e0
  have e1 := h P
  rw [Fin.sum_univ_six] at e1
  change (1 - dist (p P) (p Q) ^ 2) * f 0 + (1 - dist (p P) (p P) ^ 2) * f 1 + (1 - dist (p P) (p D) ^ 2) * f 2 + (1 - dist (p P) (p U) ^ 2) * f 3 + (1 - dist (p P) (p V) ^ 2) * f 4 + (1 - dist (p P) (p Z) ^ 2) * f 5 = c at e1
  rw [show dist (p P) (p Q) ^ 2 = 1 + wp from (by rw [dist_comm, hQP]), self_of p P, hPD, hPU, hPV, hPZ] at e1
  have e2 := h D
  rw [Fin.sum_univ_six] at e2
  change (1 - dist (p D) (p Q) ^ 2) * f 0 + (1 - dist (p D) (p P) ^ 2) * f 1 + (1 - dist (p D) (p D) ^ 2) * f 2 + (1 - dist (p D) (p U) ^ 2) * f 3 + (1 - dist (p D) (p V) ^ 2) * f 4 + (1 - dist (p D) (p Z) ^ 2) * f 5 = c at e2
  rw [show dist (p D) (p Q) ^ 2 = 1 + wq from (by rw [dist_comm, hQD]), show dist (p D) (p P) ^ 2 = 1 from (by rw [dist_comm, hPD]), self_of p D, hDU, hDV, hDZ] at e2
  have e3 := h U
  rw [Fin.sum_univ_six] at e3
  change (1 - dist (p U) (p Q) ^ 2) * f 0 + (1 - dist (p U) (p P) ^ 2) * f 1 + (1 - dist (p U) (p D) ^ 2) * f 2 + (1 - dist (p U) (p U) ^ 2) * f 3 + (1 - dist (p U) (p V) ^ 2) * f 4 + (1 - dist (p U) (p Z) ^ 2) * f 5 = c at e3
  rw [show dist (p U) (p Q) ^ 2 = 1 from (by rw [dist_comm, hQU]), show dist (p U) (p P) ^ 2 = 1 from (by rw [dist_comm, hPU]), show dist (p U) (p D) ^ 2 = 1 from (by rw [dist_comm, hDU]), self_of p U, hUV, hUZ] at e3
  have e4 := h V
  rw [Fin.sum_univ_six] at e4
  change (1 - dist (p V) (p Q) ^ 2) * f 0 + (1 - dist (p V) (p P) ^ 2) * f 1 + (1 - dist (p V) (p D) ^ 2) * f 2 + (1 - dist (p V) (p U) ^ 2) * f 3 + (1 - dist (p V) (p V) ^ 2) * f 4 + (1 - dist (p V) (p Z) ^ 2) * f 5 = c at e4
  rw [show dist (p V) (p Q) ^ 2 = 1 from (by rw [dist_comm, hQV]), show dist (p V) (p P) ^ 2 = 1 from (by rw [dist_comm, hPV]), show dist (p V) (p D) ^ 2 = 1 from (by rw [dist_comm, hDV]), show dist (p V) (p U) ^ 2 = 1 + wu from (by rw [dist_comm, hUV]), self_of p V, hVZ] at e4
  have e5 := h Z
  rw [Fin.sum_univ_six] at e5
  change (1 - dist (p Z) (p Q) ^ 2) * f 0 + (1 - dist (p Z) (p P) ^ 2) * f 1 + (1 - dist (p Z) (p D) ^ 2) * f 2 + (1 - dist (p Z) (p U) ^ 2) * f 3 + (1 - dist (p Z) (p V) ^ 2) * f 4 + (1 - dist (p Z) (p Z) ^ 2) * f 5 = c at e5
  rw [show dist (p Z) (p Q) ^ 2 = 1 from (by rw [dist_comm, hQZ]), show dist (p Z) (p P) ^ 2 = 1 from (by rw [dist_comm, hPZ]), show dist (p Z) (p D) ^ 2 = 1 from (by rw [dist_comm, hDZ]), show dist (p Z) (p U) ^ 2 = 1 + wu from (by rw [dist_comm, hUZ]), show dist (p Z) (p V) ^ 2 = 1 + wu from (by rw [dist_comm, hVZ]), self_of p Z] at e5
  have a0 : (-2*wp^2*wu^2 + 2*wp^2*wu + 4*wp^2 + 4*wp*wq*wu^2 + 2*wp*wq*wu - 2*wp*wq + 4*wp*wu^2 + 2*wp*wu - 2*wp - 2*wq^2*wu^2 + 2*wq^2*wu + 4*wq^2 + 4*wq*wu^2 + 2*wq*wu - 2*wq + 6*wu^2 - 6) * f 0 = 0 := by
    linear_combination (2*wp*wu^2 + wp*wu - wp + 2*wq*wu^2 + wq*wu - wq + 2*wu^2 + wu - 1) * h0 + (4*wu^2 - wu - 5) * e0 + (2*wp*wu^2 - 2*wp*wu - 4*wp - 2*wq*wu^2 - wq*wu + wq - 2*wu^2 - wu + 1) * e1 + (-2*wp*wu^2 - wp*wu + wp + 2*wq*wu^2 - 2*wq*wu - 4*wq - 2*wu^2 - wu + 1) * e2 + (wp*wu + wp + wq*wu + wq + wu + 1) * e3 + (wp*wu + wp + wq*wu + wq + wu + 1) * e4 + (wp*wu + wp + wq*wu + wq + wu + 1) * e5
  have a1 : (-2*wp^2*wu^2 + 2*wp^2*wu + 4*wp^2 + 4*wp*wq*wu^2 + 2*wp*wq*wu - 2*wp*wq + 4*wp*wu^2 + 2*wp*wu - 2*wp - 2*wq^2*wu^2 + 2*wq^2*wu + 4*wq^2 + 4*wq*wu^2 + 2*wq*wu - 2*wq + 6*wu^2 - 6) * f 1 = 0 := by
    linear_combination (2*wp*wq*wu^2 + wp*wq*wu - wp*wq + 2*wp*wu^2 + wp*wu - wp - 2*wq^2*wu^2 - wq^2*wu + wq^2 + 2*wu^2 + wu - 1) * h0 + (2*wp*wu^2 - 2*wp*wu - 4*wp - 2*wq*wu^2 - wq*wu + wq - 2*wu^2 - wu + 1) * e0 + (3*wq^2*wu + 3*wq^2 + 4*wq*wu^2 + 2*wq*wu - 2*wq + 4*wu^2 - wu - 5) * e1 + (-3*wp*wq*wu - 3*wp*wq - 2*wp*wu^2 - wp*wu + wp - 2*wq*wu^2 - wq*wu + wq - 2*wu^2 - wu + 1) * e2 + (wp*wq*wu + wp*wq + wp*wu + wp - wq^2*wu - wq^2 + wu + 1) * e3 + (wp*wq*wu + wp*wq + wp*wu + wp - wq^2*wu - wq^2 + wu + 1) * e4 + (wp*wq*wu + wp*wq + wp*wu + wp - wq^2*wu - wq^2 + wu + 1) * e5
  have a2 : (-2*wp^2*wu^2 + 2*wp^2*wu + 4*wp^2 + 4*wp*wq*wu^2 + 2*wp*wq*wu - 2*wp*wq + 4*wp*wu^2 + 2*wp*wu - 2*wp - 2*wq^2*wu^2 + 2*wq^2*wu + 4*wq^2 + 4*wq*wu^2 + 2*wq*wu - 2*wq + 6*wu^2 - 6) * f 2 = 0 := by
    linear_combination (-2*wp^2*wu^2 - wp^2*wu + wp^2 + 2*wp*wq*wu^2 + wp*wq*wu - wp*wq + 2*wq*wu^2 + wq*wu - wq + 2*wu^2 + wu - 1) * h0 + (-2*wp*wu^2 - wp*wu + wp + 2*wq*wu^2 - 2*wq*wu - 4*wq - 2*wu^2 - wu + 1) * e0 + (-3*wp*wq*wu - 3*wp*wq - 2*wp*wu^2 - wp*wu + wp - 2*wq*wu^2 - wq*wu + wq - 2*wu^2 - wu + 1) * e1 + (3*wp^2*wu + 3*wp^2 + 4*wp*wu^2 + 2*wp*wu - 2*wp + 4*wu^2 - wu - 5) * e2 + (-wp^2*wu - wp^2 + wp*wq*wu + wp*wq + wq*wu + wq + wu + 1) * e3 + (-wp^2*wu - wp^2 + wp*wq*wu + wp*wq + wq*wu + wq + wu + 1) * e4 + (-wp^2*wu - wp^2 + wp*wq*wu + wp*wq + wq*wu + wq + wu + 1) * e5
  have a3 : (-2*wp^2*wu^2 + 2*wp^2*wu + 4*wp^2 + 4*wp*wq*wu^2 + 2*wp*wq*wu - 2*wp*wq + 4*wp*wu^2 + 2*wp*wu - 2*wp - 2*wq^2*wu^2 + 2*wq^2*wu + 4*wq^2 + 4*wq*wu^2 + 2*wq*wu - 2*wq + 6*wu^2 - 6) * f 3 = 0 := by
    linear_combination (wp^2*wu + wp^2 + wq^2*wu + wq^2 - wu - 1) * h0 + (wp*wu + wp + wq*wu + wq + wu + 1) * e0 + (wp*wq*wu + wp*wq + wp*wu + wp - wq^2*wu - wq^2 + wu + 1) * e1 + (-wp^2*wu - wp^2 + wp*wq*wu + wp*wq + wq*wu + wq + wu + 1) * e2 + (-wp^2*wu + 3*wp^2 + 2*wp*wq*wu - 2*wp*wq + 2*wp*wu - 2*wp - wq^2*wu + 3*wq^2 + 2*wq*wu - 2*wq + 3*wu - 5) * e3 + (wp^2*wu - wp^2 - 2*wp*wq*wu - 2*wp*wu + wq^2*wu - wq^2 - 2*wq*wu - 3*wu + 1) * e4 + (wp^2*wu - wp^2 - 2*wp*wq*wu - 2*wp*wu + wq^2*wu - wq^2 - 2*wq*wu - 3*wu + 1) * e5
  have a4 : (-2*wp^2*wu^2 + 2*wp^2*wu + 4*wp^2 + 4*wp*wq*wu^2 + 2*wp*wq*wu - 2*wp*wq + 4*wp*wu^2 + 2*wp*wu - 2*wp - 2*wq^2*wu^2 + 2*wq^2*wu + 4*wq^2 + 4*wq*wu^2 + 2*wq*wu - 2*wq + 6*wu^2 - 6) * f 4 = 0 := by
    linear_combination (wp^2*wu + wp^2 + wq^2*wu + wq^2 - wu - 1) * h0 + (wp*wu + wp + wq*wu + wq + wu + 1) * e0 + (wp*wq*wu + wp*wq + wp*wu + wp - wq^2*wu - wq^2 + wu + 1) * e1 + (-wp^2*wu - wp^2 + wp*wq*wu + wp*wq + wq*wu + wq + wu + 1) * e2 + (wp^2*wu - wp^2 - 2*wp*wq*wu - 2*wp*wu + wq^2*wu - wq^2 - 2*wq*wu - 3*wu + 1) * e3 + (-wp^2*wu + 3*wp^2 + 2*wp*wq*wu - 2*wp*wq + 2*wp*wu - 2*wp - wq^2*wu + 3*wq^2 + 2*wq*wu - 2*wq + 3*wu - 5) * e4 + (wp^2*wu - wp^2 - 2*wp*wq*wu - 2*wp*wu + wq^2*wu - wq^2 - 2*wq*wu - 3*wu + 1) * e5
  have a5 : (-2*wp^2*wu^2 + 2*wp^2*wu + 4*wp^2 + 4*wp*wq*wu^2 + 2*wp*wq*wu - 2*wp*wq + 4*wp*wu^2 + 2*wp*wu - 2*wp - 2*wq^2*wu^2 + 2*wq^2*wu + 4*wq^2 + 4*wq*wu^2 + 2*wq*wu - 2*wq + 6*wu^2 - 6) * f 5 = 0 := by
    linear_combination (wp^2*wu + wp^2 + wq^2*wu + wq^2 - wu - 1) * h0 + (wp*wu + wp + wq*wu + wq + wu + 1) * e0 + (wp*wq*wu + wp*wq + wp*wu + wp - wq^2*wu - wq^2 + wu + 1) * e1 + (-wp^2*wu - wp^2 + wp*wq*wu + wp*wq + wq*wu + wq + wu + 1) * e2 + (wp^2*wu - wp^2 - 2*wp*wq*wu - 2*wp*wu + wq^2*wu - wq^2 - 2*wq*wu - 3*wu + 1) * e3 + (wp^2*wu - wp^2 - 2*wp*wq*wu - 2*wp*wu + wq^2*wu - wq^2 - 2*wq*wu - 3*wu + 1) * e4 + (-wp^2*wu + 3*wp^2 + 2*wp*wq*wu - 2*wp*wq + 2*wp*wu - 2*wp - wq^2*wu + 3*wq^2 + 2*wq*wu - 2*wq + 3*wu - 5) * e5
  refine (mul_eq_zero.1 (?_ : _ * f i = 0)).resolve_right hi
  fin_cases i
  exacts [a0, a1, a2, a3, a4, a5]

/-- The weight `x` of `T`, `D`. -/
theorem rel_out {p : Fin n → E 4} (hl : Layout p) {T D P U V Z : Fin n} {wa wu wx : ℝ}
    (hJ : Function.Injective ![T, D, P, U, V, Z])
    (hTD : dist (p T) (p D) ^ 2 = 1 + wx)
    (hTP : dist (p T) (p P) ^ 2 = 1)
    (hTU : dist (p T) (p U) ^ 2 = 1 + wa)
    (hTV : dist (p T) (p V) ^ 2 = 1)
    (hTZ : dist (p T) (p Z) ^ 2 = 1)
    (hDP : dist (p D) (p P) ^ 2 = 1)
    (hDU : dist (p D) (p U) ^ 2 = 1)
    (hDV : dist (p D) (p V) ^ 2 = 1)
    (hDZ : dist (p D) (p Z) ^ 2 = 1)
    (hPU : dist (p P) (p U) ^ 2 = 1)
    (hPV : dist (p P) (p V) ^ 2 = 1)
    (hPZ : dist (p P) (p Z) ^ 2 = 1)
    (hUV : dist (p U) (p V) ^ 2 = 1 + wu)
    (hUZ : dist (p U) (p Z) ^ 2 = 1 + wu)
    (hVZ : dist (p V) (p Z) ^ 2 = 1 + wu)
    : -2*wa^2*wu^2 + 2*wa^2*wu + 4*wa^2 - 2*wa*wu^2*wx - 2*wa*wu^2 - 4*wa*wu*wx - 4*wa*wu - 2*wa*wx - 2*wa - 2*wu^3*wx^2 + 4*wu^3*wx + 6*wu^3 + 6*wu^2*wx + 6*wu^2 + 6*wu*wx^2 - 6*wu + 4*wx^2 - 2*wx - 6 = 0 := by
  obtain ⟨f, c, ⟨i, hi⟩, h0, h⟩ : ∃ (f : Fin 6 → ℝ) (c : ℝ), (∃ i, f i ≠ 0) ∧ ∑ i, f i = 0 ∧
      ∀ x : Fin n, ∑ i : Fin 6, (1 - dist (p x) (p (![T, D, P, U, V, Z] i)) ^ 2) * f i = c :=
    dependence hl _ hJ
  rw [Fin.sum_univ_six] at h0
  have e0 := h T
  rw [Fin.sum_univ_six] at e0
  change (1 - dist (p T) (p T) ^ 2) * f 0 + (1 - dist (p T) (p D) ^ 2) * f 1 + (1 - dist (p T) (p P) ^ 2) * f 2 + (1 - dist (p T) (p U) ^ 2) * f 3 + (1 - dist (p T) (p V) ^ 2) * f 4 + (1 - dist (p T) (p Z) ^ 2) * f 5 = c at e0
  rw [self_of p T, hTD, hTP, hTU, hTV, hTZ] at e0
  have e1 := h D
  rw [Fin.sum_univ_six] at e1
  change (1 - dist (p D) (p T) ^ 2) * f 0 + (1 - dist (p D) (p D) ^ 2) * f 1 + (1 - dist (p D) (p P) ^ 2) * f 2 + (1 - dist (p D) (p U) ^ 2) * f 3 + (1 - dist (p D) (p V) ^ 2) * f 4 + (1 - dist (p D) (p Z) ^ 2) * f 5 = c at e1
  rw [show dist (p D) (p T) ^ 2 = 1 + wx from (by rw [dist_comm, hTD]), self_of p D, hDP, hDU, hDV, hDZ] at e1
  have e2 := h P
  rw [Fin.sum_univ_six] at e2
  change (1 - dist (p P) (p T) ^ 2) * f 0 + (1 - dist (p P) (p D) ^ 2) * f 1 + (1 - dist (p P) (p P) ^ 2) * f 2 + (1 - dist (p P) (p U) ^ 2) * f 3 + (1 - dist (p P) (p V) ^ 2) * f 4 + (1 - dist (p P) (p Z) ^ 2) * f 5 = c at e2
  rw [show dist (p P) (p T) ^ 2 = 1 from (by rw [dist_comm, hTP]), show dist (p P) (p D) ^ 2 = 1 from (by rw [dist_comm, hDP]), self_of p P, hPU, hPV, hPZ] at e2
  have e3 := h U
  rw [Fin.sum_univ_six] at e3
  change (1 - dist (p U) (p T) ^ 2) * f 0 + (1 - dist (p U) (p D) ^ 2) * f 1 + (1 - dist (p U) (p P) ^ 2) * f 2 + (1 - dist (p U) (p U) ^ 2) * f 3 + (1 - dist (p U) (p V) ^ 2) * f 4 + (1 - dist (p U) (p Z) ^ 2) * f 5 = c at e3
  rw [show dist (p U) (p T) ^ 2 = 1 + wa from (by rw [dist_comm, hTU]), show dist (p U) (p D) ^ 2 = 1 from (by rw [dist_comm, hDU]), show dist (p U) (p P) ^ 2 = 1 from (by rw [dist_comm, hPU]), self_of p U, hUV, hUZ] at e3
  have e4 := h V
  rw [Fin.sum_univ_six] at e4
  change (1 - dist (p V) (p T) ^ 2) * f 0 + (1 - dist (p V) (p D) ^ 2) * f 1 + (1 - dist (p V) (p P) ^ 2) * f 2 + (1 - dist (p V) (p U) ^ 2) * f 3 + (1 - dist (p V) (p V) ^ 2) * f 4 + (1 - dist (p V) (p Z) ^ 2) * f 5 = c at e4
  rw [show dist (p V) (p T) ^ 2 = 1 from (by rw [dist_comm, hTV]), show dist (p V) (p D) ^ 2 = 1 from (by rw [dist_comm, hDV]), show dist (p V) (p P) ^ 2 = 1 from (by rw [dist_comm, hPV]), show dist (p V) (p U) ^ 2 = 1 + wu from (by rw [dist_comm, hUV]), self_of p V, hVZ] at e4
  have e5 := h Z
  rw [Fin.sum_univ_six] at e5
  change (1 - dist (p Z) (p T) ^ 2) * f 0 + (1 - dist (p Z) (p D) ^ 2) * f 1 + (1 - dist (p Z) (p P) ^ 2) * f 2 + (1 - dist (p Z) (p U) ^ 2) * f 3 + (1 - dist (p Z) (p V) ^ 2) * f 4 + (1 - dist (p Z) (p Z) ^ 2) * f 5 = c at e5
  rw [show dist (p Z) (p T) ^ 2 = 1 from (by rw [dist_comm, hTZ]), show dist (p Z) (p D) ^ 2 = 1 from (by rw [dist_comm, hDZ]), show dist (p Z) (p P) ^ 2 = 1 from (by rw [dist_comm, hPZ]), show dist (p Z) (p U) ^ 2 = 1 + wu from (by rw [dist_comm, hUZ]), show dist (p Z) (p V) ^ 2 = 1 + wu from (by rw [dist_comm, hVZ]), self_of p Z] at e5
  have a0 : (-2*wa^2*wu^2 + 2*wa^2*wu + 4*wa^2 - 2*wa*wu^2*wx - 2*wa*wu^2 - 4*wa*wu*wx - 4*wa*wu - 2*wa*wx - 2*wa - 2*wu^3*wx^2 + 4*wu^3*wx + 6*wu^3 + 6*wu^2*wx + 6*wu^2 + 6*wu*wx^2 - 6*wu + 4*wx^2 - 2*wx - 6) * f 0 = 0 := by
    linear_combination (-wa*wu^2 - 2*wa*wu - wa + 2*wu^3*wx + 2*wu^3 + 3*wu^2*wx + 3*wu^2 - wx - 1) * h0 + (4*wu^3 + 3*wu^2 - 6*wu - 5) * e0 + (wa*wu^2 + 2*wa*wu + wa + 2*wu^3*wx - 2*wu^3 - 3*wu^2 - 6*wu*wx - 4*wx + 1) * e1 + (wa*wu^2 + 2*wa*wu + wa - 2*wu^3*wx - 2*wu^3 - 3*wu^2*wx - 3*wu^2 + wx + 1) * e2 + (2*wa*wu^2 - 2*wa*wu - 4*wa + wu^2*wx + wu^2 + 2*wu*wx + 2*wu + wx + 1) * e3 + (-2*wa*wu^2 - wa*wu + wa + wu^2*wx + wu^2 + 2*wu*wx + 2*wu + wx + 1) * e4 + (-2*wa*wu^2 - wa*wu + wa + wu^2*wx + wu^2 + 2*wu*wx + 2*wu + wx + 1) * e5
  have a1 : (-2*wa^2*wu^2 + 2*wa^2*wu + 4*wa^2 - 2*wa*wu^2*wx - 2*wa*wu^2 - 4*wa*wu*wx - 4*wa*wu - 2*wa*wx - 2*wa - 2*wu^3*wx^2 + 4*wu^3*wx + 6*wu^3 + 6*wu^2*wx + 6*wu^2 + 6*wu*wx^2 - 6*wu + 4*wx^2 - 2*wx - 6) * f 1 = 0 := by
    linear_combination (-wa^2*wu^2 + wa^2 - wa*wu^2*wx - 2*wa*wu*wx - wa*wx + 2*wu^3*wx + 2*wu^3 + 3*wu^2*wx + 3*wu^2 - wx - 1) * h0 + (wa*wu^2 + 2*wa*wu + wa + 2*wu^3*wx - 2*wu^3 - 3*wu^2 - 6*wu*wx - 4*wx + 1) * e0 + (-wa^2*wu^2 + 2*wa^2*wu + 3*wa^2 - 2*wa*wu^2 - 4*wa*wu - 2*wa + 4*wu^3 + 3*wu^2 - 6*wu - 5) * e1 + (wa^2*wu^2 - wa^2 + wa*wu^2*wx + 2*wa*wu*wx + wa*wx - 2*wu^3*wx - 2*wu^3 - 3*wu^2*wx - 3*wu^2 + wx + 1) * e2 + (wa*wu^2*wx - wa*wu^2 - 2*wa*wu*wx - 3*wa*wx + wa + wu^2*wx + wu^2 + 2*wu*wx + 2*wu + wx + 1) * e3 + (-wa^2*wu - wa^2 - wa*wu^2*wx + wa*wu^2 + wa*wu + wa*wx + wu^2*wx + wu^2 + 2*wu*wx + 2*wu + wx + 1) * e4 + (-wa^2*wu - wa^2 - wa*wu^2*wx + wa*wu^2 + wa*wu + wa*wx + wu^2*wx + wu^2 + 2*wu*wx + 2*wu + wx + 1) * e5
  have a2 : (-2*wa^2*wu^2 + 2*wa^2*wu + 4*wa^2 - 2*wa*wu^2*wx - 2*wa*wu^2 - 4*wa*wu*wx - 4*wa*wu - 2*wa*wx - 2*wa - 2*wu^3*wx^2 + 4*wu^3*wx + 6*wu^3 + 6*wu^2*wx + 6*wu^2 + 6*wu*wx^2 - 6*wu + 4*wx^2 - 2*wx - 6) * f 2 = 0 := by
    linear_combination (-wa^2*wu^2 + wa^2 - 2*wu^3*wx^2 + 2*wu^3 - 3*wu^2*wx^2 + 3*wu^2 + wx^2 - 1) * h0 + (wa*wu^2 + 2*wa*wu + wa - 2*wu^3*wx - 2*wu^3 - 3*wu^2*wx - 3*wu^2 + wx + 1) * e0 + (wa^2*wu^2 - wa^2 + wa*wu^2*wx + 2*wa*wu*wx + wa*wx - 2*wu^3*wx - 2*wu^3 - 3*wu^2*wx - 3*wu^2 + wx + 1) * e1 + (-wa^2*wu^2 + 2*wa^2*wu + 3*wa^2 - 2*wa*wu^2*wx - 2*wa*wu^2 - 4*wa*wu*wx - 4*wa*wu - 2*wa*wx - 2*wa + 4*wu^3*wx + 4*wu^3 + 3*wu^2*wx^2 + 6*wu^2*wx + 3*wu^2 + 6*wu*wx^2 - 6*wu + 3*wx^2 - 2*wx - 5) * e2 + (-wa*wu^2*wx - wa*wu^2 + wa*wx + wa - wu^2*wx^2 + wu^2 - 2*wu*wx^2 + 2*wu - wx^2 + 1) * e3 + (-wa^2*wu - wa^2 + wa*wu^2*wx + wa*wu^2 + wa*wu*wx + wa*wu - wu^2*wx^2 + wu^2 - 2*wu*wx^2 + 2*wu - wx^2 + 1) * e4 + (-wa^2*wu - wa^2 + wa*wu^2*wx + wa*wu^2 + wa*wu*wx + wa*wu - wu^2*wx^2 + wu^2 - 2*wu*wx^2 + 2*wu - wx^2 + 1) * e5
  have a3 : (-2*wa^2*wu^2 + 2*wa^2*wu + 4*wa^2 - 2*wa*wu^2*wx - 2*wa*wu^2 - 4*wa*wu*wx - 4*wa*wu - 2*wa*wx - 2*wa - 2*wu^3*wx^2 + 4*wu^3*wx + 6*wu^3 + 6*wu^2*wx + 6*wu^2 + 6*wu*wx^2 - 6*wu + 4*wx^2 - 2*wx - 6) * f 3 = 0 := by
    linear_combination (wa*wu^2*wx + wa*wu^2 - wa*wx - wa + wu^2*wx^2 - wu^2 + 2*wu*wx^2 - 2*wu + wx^2 - 1) * h0 + (2*wa*wu^2 - 2*wa*wu - 4*wa + wu^2*wx + wu^2 + 2*wu*wx + 2*wu + wx + 1) * e0 + (wa*wu^2*wx - wa*wu^2 - 2*wa*wu*wx - 3*wa*wx + wa + wu^2*wx + wu^2 + 2*wu*wx + 2*wu + wx + 1) * e1 + (-wa*wu^2*wx - wa*wu^2 + wa*wx + wa - wu^2*wx^2 + wu^2 - 2*wu*wx^2 + 2*wu - wx^2 + 1) * e2 + (-wu^2*wx^2 + 2*wu^2*wx + 3*wu^2 + 2*wu*wx^2 - 2*wu + 3*wx^2 - 2*wx - 5) * e3 + (wa*wu*wx + wa*wu + wa*wx + wa + wu^2*wx^2 - 2*wu^2*wx - 3*wu^2 - 2*wu*wx - 2*wu - wx^2 + 1) * e4 + (wa*wu*wx + wa*wu + wa*wx + wa + wu^2*wx^2 - 2*wu^2*wx - 3*wu^2 - 2*wu*wx - 2*wu - wx^2 + 1) * e5
  have a4 : (-2*wa^2*wu^2 + 2*wa^2*wu + 4*wa^2 - 2*wa*wu^2*wx - 2*wa*wu^2 - 4*wa*wu*wx - 4*wa*wu - 2*wa*wx - 2*wa - 2*wu^3*wx^2 + 4*wu^3*wx + 6*wu^3 + 6*wu^2*wx + 6*wu^2 + 6*wu*wx^2 - 6*wu + 4*wx^2 - 2*wx - 6) * f 4 = 0 := by
    linear_combination (wa^2*wu + wa^2 - wa*wu^2*wx - wa*wu^2 - wa*wu*wx - wa*wu + wu^2*wx^2 - wu^2 + 2*wu*wx^2 - 2*wu + wx^2 - 1) * h0 + (-2*wa*wu^2 - wa*wu + wa + wu^2*wx + wu^2 + 2*wu*wx + 2*wu + wx + 1) * e0 + (-wa^2*wu - wa^2 - wa*wu^2*wx + wa*wu^2 + wa*wu + wa*wx + wu^2*wx + wu^2 + 2*wu*wx + 2*wu + wx + 1) * e1 + (-wa^2*wu - wa^2 + wa*wu^2*wx + wa*wu^2 + wa*wu*wx + wa*wu - wu^2*wx^2 + wu^2 - 2*wu*wx^2 + 2*wu - wx^2 + 1) * e2 + (wa*wu*wx + wa*wu + wa*wx + wa + wu^2*wx^2 - 2*wu^2*wx - 3*wu^2 - 2*wu*wx - 2*wu - wx^2 + 1) * e3 + (3*wa^2 - 2*wa*wu*wx - 2*wa*wu - 2*wa*wx - 2*wa - wu^2*wx^2 + 2*wu^2*wx + 3*wu^2 + 2*wu*wx^2 - 2*wu + 3*wx^2 - 2*wx - 5) * e4 + (2*wa^2*wu - wa^2 + wu^2*wx^2 - 2*wu^2*wx - 3*wu^2 - 2*wu*wx - 2*wu - wx^2 + 1) * e5
  have a5 : (-2*wa^2*wu^2 + 2*wa^2*wu + 4*wa^2 - 2*wa*wu^2*wx - 2*wa*wu^2 - 4*wa*wu*wx - 4*wa*wu - 2*wa*wx - 2*wa - 2*wu^3*wx^2 + 4*wu^3*wx + 6*wu^3 + 6*wu^2*wx + 6*wu^2 + 6*wu*wx^2 - 6*wu + 4*wx^2 - 2*wx - 6) * f 5 = 0 := by
    linear_combination (wa^2*wu + wa^2 - wa*wu^2*wx - wa*wu^2 - wa*wu*wx - wa*wu + wu^2*wx^2 - wu^2 + 2*wu*wx^2 - 2*wu + wx^2 - 1) * h0 + (-2*wa*wu^2 - wa*wu + wa + wu^2*wx + wu^2 + 2*wu*wx + 2*wu + wx + 1) * e0 + (-wa^2*wu - wa^2 - wa*wu^2*wx + wa*wu^2 + wa*wu + wa*wx + wu^2*wx + wu^2 + 2*wu*wx + 2*wu + wx + 1) * e1 + (-wa^2*wu - wa^2 + wa*wu^2*wx + wa*wu^2 + wa*wu*wx + wa*wu - wu^2*wx^2 + wu^2 - 2*wu*wx^2 + 2*wu - wx^2 + 1) * e2 + (wa*wu*wx + wa*wu + wa*wx + wa + wu^2*wx^2 - 2*wu^2*wx - 3*wu^2 - 2*wu*wx - 2*wu - wx^2 + 1) * e3 + (2*wa^2*wu - wa^2 + wu^2*wx^2 - 2*wu^2*wx - 3*wu^2 - 2*wu*wx - 2*wu - wx^2 + 1) * e4 + (3*wa^2 - 2*wa*wu*wx - 2*wa*wu - 2*wa*wx - 2*wa - wu^2*wx^2 + 2*wu^2*wx + 3*wu^2 + 2*wu*wx^2 - 2*wu + 3*wx^2 - 2*wx - 5) * e5
  refine (mul_eq_zero.1 (?_ : _ * f i = 0)).resolve_right hi
  fin_cases i
  exacts [a0, a1, a2, a3, a4, a5]

/-- The weight `x` again. -/
theorem rel_in {p : Fin n → E 4} (hl : Layout p) {Q T Y V Z D : Fin n} {wq wu wx : ℝ}
    (hJ : Function.Injective ![Q, T, Y, V, Z, D])
    (hQT : dist (p Q) (p T) ^ 2 = 1)
    (hQY : dist (p Q) (p Y) ^ 2 = 1)
    (hQV : dist (p Q) (p V) ^ 2 = 1)
    (hQZ : dist (p Q) (p Z) ^ 2 = 1)
    (hQD : dist (p Q) (p D) ^ 2 = 1 + wq)
    (hTY : dist (p T) (p Y) ^ 2 = 1)
    (hTV : dist (p T) (p V) ^ 2 = 1)
    (hTZ : dist (p T) (p Z) ^ 2 = 1)
    (hTD : dist (p T) (p D) ^ 2 = 1 + wx)
    (hYV : dist (p Y) (p V) ^ 2 = 1)
    (hYZ : dist (p Y) (p Z) ^ 2 = 1)
    (hYD : dist (p Y) (p D) ^ 2 = 1)
    (hVZ : dist (p V) (p Z) ^ 2 = 1 + wu)
    (hVD : dist (p V) (p D) ^ 2 = 1)
    (hZD : dist (p Z) (p D) ^ 2 = 1)
    : -2*wq^2*wu^2 + 2*wq^2*wu + 4*wq^2 + 2*wq*wu^2*wx + 2*wq*wu^2 - 2*wq*wx - 2*wq - 2*wu^2*wx^2 + 2*wu^2*wx + 4*wu^2 + 2*wu*wx^2 - 2*wu + 4*wx^2 - 2*wx - 6 = 0 := by
  obtain ⟨f, c, ⟨i, hi⟩, h0, h⟩ : ∃ (f : Fin 6 → ℝ) (c : ℝ), (∃ i, f i ≠ 0) ∧ ∑ i, f i = 0 ∧
      ∀ x : Fin n, ∑ i : Fin 6, (1 - dist (p x) (p (![Q, T, Y, V, Z, D] i)) ^ 2) * f i = c :=
    dependence hl _ hJ
  rw [Fin.sum_univ_six] at h0
  have e0 := h Q
  rw [Fin.sum_univ_six] at e0
  change (1 - dist (p Q) (p Q) ^ 2) * f 0 + (1 - dist (p Q) (p T) ^ 2) * f 1 + (1 - dist (p Q) (p Y) ^ 2) * f 2 + (1 - dist (p Q) (p V) ^ 2) * f 3 + (1 - dist (p Q) (p Z) ^ 2) * f 4 + (1 - dist (p Q) (p D) ^ 2) * f 5 = c at e0
  rw [self_of p Q, hQT, hQY, hQV, hQZ, hQD] at e0
  have e1 := h T
  rw [Fin.sum_univ_six] at e1
  change (1 - dist (p T) (p Q) ^ 2) * f 0 + (1 - dist (p T) (p T) ^ 2) * f 1 + (1 - dist (p T) (p Y) ^ 2) * f 2 + (1 - dist (p T) (p V) ^ 2) * f 3 + (1 - dist (p T) (p Z) ^ 2) * f 4 + (1 - dist (p T) (p D) ^ 2) * f 5 = c at e1
  rw [show dist (p T) (p Q) ^ 2 = 1 from (by rw [dist_comm, hQT]), self_of p T, hTY, hTV, hTZ, hTD] at e1
  have e2 := h Y
  rw [Fin.sum_univ_six] at e2
  change (1 - dist (p Y) (p Q) ^ 2) * f 0 + (1 - dist (p Y) (p T) ^ 2) * f 1 + (1 - dist (p Y) (p Y) ^ 2) * f 2 + (1 - dist (p Y) (p V) ^ 2) * f 3 + (1 - dist (p Y) (p Z) ^ 2) * f 4 + (1 - dist (p Y) (p D) ^ 2) * f 5 = c at e2
  rw [show dist (p Y) (p Q) ^ 2 = 1 from (by rw [dist_comm, hQY]), show dist (p Y) (p T) ^ 2 = 1 from (by rw [dist_comm, hTY]), self_of p Y, hYV, hYZ, hYD] at e2
  have e3 := h V
  rw [Fin.sum_univ_six] at e3
  change (1 - dist (p V) (p Q) ^ 2) * f 0 + (1 - dist (p V) (p T) ^ 2) * f 1 + (1 - dist (p V) (p Y) ^ 2) * f 2 + (1 - dist (p V) (p V) ^ 2) * f 3 + (1 - dist (p V) (p Z) ^ 2) * f 4 + (1 - dist (p V) (p D) ^ 2) * f 5 = c at e3
  rw [show dist (p V) (p Q) ^ 2 = 1 from (by rw [dist_comm, hQV]), show dist (p V) (p T) ^ 2 = 1 from (by rw [dist_comm, hTV]), show dist (p V) (p Y) ^ 2 = 1 from (by rw [dist_comm, hYV]), self_of p V, hVZ, hVD] at e3
  have e4 := h Z
  rw [Fin.sum_univ_six] at e4
  change (1 - dist (p Z) (p Q) ^ 2) * f 0 + (1 - dist (p Z) (p T) ^ 2) * f 1 + (1 - dist (p Z) (p Y) ^ 2) * f 2 + (1 - dist (p Z) (p V) ^ 2) * f 3 + (1 - dist (p Z) (p Z) ^ 2) * f 4 + (1 - dist (p Z) (p D) ^ 2) * f 5 = c at e4
  rw [show dist (p Z) (p Q) ^ 2 = 1 from (by rw [dist_comm, hQZ]), show dist (p Z) (p T) ^ 2 = 1 from (by rw [dist_comm, hTZ]), show dist (p Z) (p Y) ^ 2 = 1 from (by rw [dist_comm, hYZ]), show dist (p Z) (p V) ^ 2 = 1 + wu from (by rw [dist_comm, hVZ]), self_of p Z, hZD] at e4
  have e5 := h D
  rw [Fin.sum_univ_six] at e5
  change (1 - dist (p D) (p Q) ^ 2) * f 0 + (1 - dist (p D) (p T) ^ 2) * f 1 + (1 - dist (p D) (p Y) ^ 2) * f 2 + (1 - dist (p D) (p V) ^ 2) * f 3 + (1 - dist (p D) (p Z) ^ 2) * f 4 + (1 - dist (p D) (p D) ^ 2) * f 5 = c at e5
  rw [show dist (p D) (p Q) ^ 2 = 1 + wq from (by rw [dist_comm, hQD]), show dist (p D) (p T) ^ 2 = 1 + wx from (by rw [dist_comm, hTD]), show dist (p D) (p Y) ^ 2 = 1 from (by rw [dist_comm, hYD]), show dist (p D) (p V) ^ 2 = 1 from (by rw [dist_comm, hVD]), show dist (p D) (p Z) ^ 2 = 1 from (by rw [dist_comm, hZD]), self_of p D] at e5
  have a0 : (-2*wq^2*wu^2 + 2*wq^2*wu + 4*wq^2 + 2*wq*wu^2*wx + 2*wq*wu^2 - 2*wq*wx - 2*wq - 2*wu^2*wx^2 + 2*wu^2*wx + 4*wu^2 + 2*wu*wx^2 - 2*wu + 4*wx^2 - 2*wx - 6) * f 0 = 0 := by
    linear_combination (wq*wu^2*wx + wq*wu^2 - wq*wx - wq - wu^2*wx^2 + wu^2 + wx^2 - 1) * h0 + (-wu^2*wx^2 + 2*wu^2*wx + 3*wu^2 + 2*wu*wx^2 - 2*wu + 3*wx^2 - 2*wx - 5) * e0 + (wq*wu^2*wx - wq*wu^2 - 2*wq*wu*wx - 3*wq*wx + wq - wu^2*wx - wu^2 + wx + 1) * e1 + (-wq*wu^2*wx - wq*wu^2 + wq*wx + wq + wu^2*wx^2 - wu^2 - wx^2 + 1) * e2 + (wq*wu*wx + wq*wu + wq*wx + wq - wu*wx^2 + wu - wx^2 + 1) * e3 + (wq*wu*wx + wq*wu + wq*wx + wq - wu*wx^2 + wu - wx^2 + 1) * e4 + (2*wq*wu^2 - 2*wq*wu - 4*wq - wu^2*wx - wu^2 + wx + 1) * e5
  have a1 : (-2*wq^2*wu^2 + 2*wq^2*wu + 4*wq^2 + 2*wq*wu^2*wx + 2*wq*wu^2 - 2*wq*wx - 2*wq - 2*wu^2*wx^2 + 2*wu^2*wx + 4*wu^2 + 2*wu*wx^2 - 2*wu + 4*wx^2 - 2*wx - 6) * f 1 = 0 := by
    linear_combination (-wq^2*wu^2 + wq^2 + wq*wu^2*wx - wq*wx + wu^2*wx + wu^2 - wx - 1) * h0 + (wq*wu^2*wx - wq*wu^2 - 2*wq*wu*wx - 3*wq*wx + wq - wu^2*wx - wu^2 + wx + 1) * e0 + (-wq^2*wu^2 + 2*wq^2*wu + 3*wq^2 + 2*wq*wu^2 - 2*wq + 3*wu^2 - 2*wu - 5) * e1 + (wq^2*wu^2 - wq^2 - wq*wu^2*wx + wq*wx - wu^2*wx - wu^2 + wx + 1) * e2 + (-wq^2*wu - wq^2 + wq*wu*wx + wq*wx + wu*wx + wu + wx + 1) * e3 + (-wq^2*wu - wq^2 + wq*wu*wx + wq*wx + wu*wx + wu + wx + 1) * e4 + (-wq*wu^2 + wq + 2*wu^2*wx - wu^2 - 2*wu*wx - 4*wx + 1) * e5
  have a2 : (-2*wq^2*wu^2 + 2*wq^2*wu + 4*wq^2 + 2*wq*wu^2*wx + 2*wq*wu^2 - 2*wq*wx - 2*wq - 2*wu^2*wx^2 + 2*wu^2*wx + 4*wu^2 + 2*wu*wx^2 - 2*wu + 4*wx^2 - 2*wx - 6) * f 2 = 0 := by
    linear_combination (-wq^2*wu^2 + wq^2 - wu^2*wx^2 + wu^2 + wx^2 - 1) * h0 + (-wq*wu^2*wx - wq*wu^2 + wq*wx + wq + wu^2*wx^2 - wu^2 - wx^2 + 1) * e0 + (wq^2*wu^2 - wq^2 - wq*wu^2*wx + wq*wx - wu^2*wx - wu^2 + wx + 1) * e1 + (-wq^2*wu^2 + 2*wq^2*wu + 3*wq^2 + 2*wq*wu^2*wx + 2*wq*wu^2 - 2*wq*wx - 2*wq - wu^2*wx^2 + 2*wu^2*wx + 3*wu^2 + 2*wu*wx^2 - 2*wu + 3*wx^2 - 2*wx - 5) * e2 + (-wq^2*wu - wq^2 - wu*wx^2 + wu - wx^2 + 1) * e3 + (-wq^2*wu - wq^2 - wu*wx^2 + wu - wx^2 + 1) * e4 + (-wq*wu^2 + wq - wu^2*wx - wu^2 + wx + 1) * e5
  have a3 : (-2*wq^2*wu^2 + 2*wq^2*wu + 4*wq^2 + 2*wq*wu^2*wx + 2*wq*wu^2 - 2*wq*wx - 2*wq - 2*wu^2*wx^2 + 2*wu^2*wx + 4*wu^2 + 2*wu*wx^2 - 2*wu + 4*wx^2 - 2*wx - 6) * f 3 = 0 := by
    linear_combination (wq^2*wu + wq^2 + wu*wx^2 - wu + wx^2 - 1) * h0 + (wq*wu*wx + wq*wu + wq*wx + wq - wu*wx^2 + wu - wx^2 + 1) * e0 + (-wq^2*wu - wq^2 + wq*wu*wx + wq*wx + wu*wx + wu + wx + 1) * e1 + (-wq^2*wu - wq^2 - wu*wx^2 + wu - wx^2 + 1) * e2 + (3*wq^2 - 2*wq*wx - 2*wq + 3*wx^2 - 2*wx - 5) * e3 + (2*wq^2*wu - wq^2 - 2*wq*wu*wx - 2*wq*wu + 2*wu*wx^2 - 2*wu*wx - 4*wu - wx^2 + 1) * e4 + (wq*wu + wq + wu*wx + wu + wx + 1) * e5
  have a4 : (-2*wq^2*wu^2 + 2*wq^2*wu + 4*wq^2 + 2*wq*wu^2*wx + 2*wq*wu^2 - 2*wq*wx - 2*wq - 2*wu^2*wx^2 + 2*wu^2*wx + 4*wu^2 + 2*wu*wx^2 - 2*wu + 4*wx^2 - 2*wx - 6) * f 4 = 0 := by
    linear_combination (wq^2*wu + wq^2 + wu*wx^2 - wu + wx^2 - 1) * h0 + (wq*wu*wx + wq*wu + wq*wx + wq - wu*wx^2 + wu - wx^2 + 1) * e0 + (-wq^2*wu - wq^2 + wq*wu*wx + wq*wx + wu*wx + wu + wx + 1) * e1 + (-wq^2*wu - wq^2 - wu*wx^2 + wu - wx^2 + 1) * e2 + (2*wq^2*wu - wq^2 - 2*wq*wu*wx - 2*wq*wu + 2*wu*wx^2 - 2*wu*wx - 4*wu - wx^2 + 1) * e3 + (3*wq^2 - 2*wq*wx - 2*wq + 3*wx^2 - 2*wx - 5) * e4 + (wq*wu + wq + wu*wx + wu + wx + 1) * e5
  have a5 : (-2*wq^2*wu^2 + 2*wq^2*wu + 4*wq^2 + 2*wq*wu^2*wx + 2*wq*wu^2 - 2*wq*wx - 2*wq - 2*wu^2*wx^2 + 2*wu^2*wx + 4*wu^2 + 2*wu*wx^2 - 2*wu + 4*wx^2 - 2*wx - 6) * f 5 = 0 := by
    linear_combination (wq*wu^2 - wq + wu^2*wx + wu^2 - wx - 1) * h0 + (2*wq*wu^2 - 2*wq*wu - 4*wq - wu^2*wx - wu^2 + wx + 1) * e0 + (-wq*wu^2 + wq + 2*wu^2*wx - wu^2 - 2*wu*wx - 4*wx + 1) * e1 + (-wq*wu^2 + wq - wu^2*wx - wu^2 + wx + 1) * e2 + (wq*wu + wq + wu*wx + wu + wx + 1) * e3 + (wq*wu + wq + wu*wx + wu + wx + 1) * e4 + (3*wu^2 - 2*wu - 5) * e5
  refine (mul_eq_zero.1 (?_ : _ * f i = 0)).resolve_right hi
  fin_cases i
  exacts [a0, a1, a2, a3, a4, a5]

end ContactProofs.Enum
