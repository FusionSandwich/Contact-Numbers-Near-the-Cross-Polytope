/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Data.C2_0_0
import ContactProofs.Search.Data.C2_1_0
import ContactProofs.Search.Data.C2_2_0
import ContactProofs.Search.Data.C2_3_0
import ContactProofs.Search.Data.C2_4_0
import ContactProofs.Search.Data.C2_5_0
import ContactProofs.Search.Data.C2_6_0
import ContactProofs.Search.Data.C3_3_0
import ContactProofs.Search.Data.C3_4_0
import ContactProofs.Search.Data.C3_5_0
import ContactProofs.Search.Data.C3_6_0
import ContactProofs.Search.Data.C3_7_0
import ContactProofs.Search.Data.C3_7_1
import ContactProofs.Search.Data.C3_7_2
import ContactProofs.Search.Data.C4_4_0
import ContactProofs.Search.Data.C4_5_0
import ContactProofs.Search.Data.C4_6_0
import ContactProofs.Search.Data.C4_7_0
import ContactProofs.Search.Data.C4_8_0
import ContactProofs.Search.Data.C4_8_1
import ContactProofs.Search.Data.C4_8_2
import ContactProofs.Search.Data.C4_8_3
import ContactProofs.Search.Data.C4_8_4
import ContactProofs.Search.Data.C4_8_5
import ContactProofs.Search.Data.C4_8_6
import ContactProofs.Search.Data.C4_8_7
import ContactProofs.Search.Data.C5_5_0
import ContactProofs.Search.Data.C5_6_0
import ContactProofs.Search.Data.C5_7_0
import ContactProofs.Search.Data.C5_8_0
import ContactProofs.Search.Data.C5_8_1
import ContactProofs.Search.Data.C5_9_0
import ContactProofs.Search.Data.C5_9_1
import ContactProofs.Search.Data.C5_9_2
import ContactProofs.Search.Data.C5_9_3
import ContactProofs.Search.Data.C5_9_4
import ContactProofs.Search.Data.C6_6_0
import ContactProofs.Search.Data.C6_7_0
import ContactProofs.Search.Data.C6_8_0
import ContactProofs.Search.Data.C6_9_0
import ContactProofs.Search.Data.C6_9_1
import ContactProofs.Search.Data.C6_10_0

/-! # All graphs at the levels two to six -/

namespace ContactProofs.Search

theorem cover2_0 : Covers 2 0 0 14 1 T2_0 := covers_zero (by decide +kernel)

theorem good2_0 : ∀ k < 1, Good 2 0 0 14 1 T2_1 (T2_0.get k) := by
  have l0 : D2_0_0.length = 1 := by decide +kernel
  have c0 := runLow_sound (by norm_num) D2_0_0 0 C2_0_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem cover2_1 : Covers 2 1 0 14 1 T2_1 :=
  covers_next (cover2_0.free (by norm_num) 1) good2_0 (by omega) (by intros; omega)

theorem good2_1 : ∀ k < 1, Good 2 1 0 14 2 T2_2 (T2_1.get k) := by
  have l0 : D2_1_0.length = 1 := by decide +kernel
  have c0 := runLow_sound (by norm_num) D2_1_0 0 C2_1_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem cover2_2 : Covers 2 2 0 14 2 T2_2 :=
  covers_next (cover2_1.free (by norm_num) 1) good2_1 (by omega) (by intros; omega)

theorem good2_2 : ∀ k < 2, Good 2 2 0 14 4 T2_3 (T2_2.get k) := by
  have l0 : D2_2_0.length = 2 := by decide +kernel
  have c0 := runLow_sound (by norm_num) D2_2_0 0 C2_2_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem cover2_3 : Covers 2 3 0 14 4 T2_3 :=
  covers_next (cover2_2.free (by norm_num) 1) good2_2 (by omega) (by intros; omega)

theorem good2_3 : ∀ k < 4, Good 2 3 0 14 11 T2_4 (T2_3.get k) := by
  have l0 : D2_3_0.length = 4 := by decide +kernel
  have c0 := runLow_sound (by norm_num) D2_3_0 0 C2_3_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem cover2_4 : Covers 2 4 0 14 11 T2_4 :=
  covers_next (cover2_3.free (by norm_num) 1) good2_3 (by omega) (by intros; omega)

theorem good2_4 : ∀ k < 11, Good 2 4 0 14 30 T2_5 (T2_4.get k) := by
  have l0 : D2_4_0.length = 11 := by decide +kernel
  have c0 := runLow_sound (by norm_num) D2_4_0 0 C2_4_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem cover2_5 : Covers 2 5 0 14 30 T2_5 :=
  covers_next (cover2_4.free (by norm_num) 1) good2_4 (by omega) (by intros; omega)

theorem good2_5 : ∀ k < 30, Good 2 5 0 14 78 T2_6 (T2_5.get k) := by
  have l0 : D2_5_0.length = 30 := by decide +kernel
  have c0 := runLow_sound (by norm_num) D2_5_0 0 C2_5_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem cover2_6 : Covers 2 6 0 14 78 T2_6 :=
  covers_next (cover2_5.free (by norm_num) 1) good2_5 (by omega) (by intros; omega)

theorem good2_6 : ∀ k < 78, Good 2 6 0 14 146 T2_7 (T2_6.get k) := by
  have l0 : D2_6_0.length = 78 := by decide +kernel
  have c0 := runLow_sound (by norm_num) D2_6_0 0 C2_6_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem cover2_7 : Covers 2 7 0 14 146 T2_7 :=
  covers_next (cover2_6.free (by norm_num) 1) good2_6 (by omega) (by intros; omega)

theorem good3_3 : ∀ k < 4, Good 3 3 1 20 1 T3_4 (T2_3.get k) := by
  have l0 : D3_3_0.length = 4 := by decide +kernel
  have c0 := runLow_sound (by norm_num) D3_3_0 0 C3_3_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem cover3_4 : Covers 3 4 1 20 1 T3_4 :=
  covers_next cover2_3 good3_3 (by omega) (by intros; omega)

theorem good3_4 : ∀ k < 11, Good 3 4 1 20 9 T3_5 (T2_4.get k) := by
  have l0 : D3_4_0.length = 11 := by decide +kernel
  have c0 := runLow_sound (by norm_num) D3_4_0 0 C3_4_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem cover3_5 : Covers 3 5 1 20 9 T3_5 :=
  covers_next cover2_4 good3_4 (by omega) (by intros; omega)

theorem good3_5 : ∀ k < 30, Good 3 5 1 20 52 T3_6 (T2_5.get k) := by
  have l0 : D3_5_0.length = 30 := by decide +kernel
  have c0 := runLow_sound (by norm_num) D3_5_0 0 C3_5_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem cover3_6 : Covers 3 6 1 20 52 T3_6 :=
  covers_next cover2_5 good3_5 (by omega) (by intros; omega)

theorem good3_6 : ∀ k < 78, Good 3 6 1 20 208 T3_7 (T2_6.get k) := by
  have l0 : D3_6_0.length = 78 := by decide +kernel
  have c0 := runLow_sound (by norm_num) D3_6_0 0 C3_6_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem cover3_7 : Covers 3 7 1 20 208 T3_7 :=
  covers_next cover2_6 good3_6 (by omega) (by intros; omega)

theorem good3_7 : ∀ k < 146, Good 3 7 1 20 433 T3_8 (T2_7.get k) := by
  have l0 : D3_7_0.length = 60 := by decide +kernel
  have c0 := runLow_sound (by norm_num) D3_7_0 0 C3_7_0
  have l1 : D3_7_1.length = 54 := by decide +kernel
  have c1 := runLow_sound (by norm_num) D3_7_1 60 C3_7_1
  have l2 : D3_7_2.length = 32 := by decide +kernel
  have c2 := runLow_sound (by norm_num) D3_7_2 114 C3_7_2
  intro k hk
  rcases Nat.lt_or_ge k 60 with h | h
  · exact c0 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 114 with h | h
  · exact c1 k (by omega) (by omega)
  exact c2 k (by omega) (by omega)

theorem cover3_8 : Covers 3 8 1 20 433 T3_8 :=
  covers_next cover2_7 good3_7 (by omega) (by intros; omega)

theorem good4_4 : ∀ k < 1, Good 4 4 2 28 1 T4_5 (T3_4.get k) := by
  have l0 : D4_4_0.length = 1 := by decide +kernel
  have c0 := runLow_sound (by norm_num) D4_4_0 0 C4_4_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem cover4_5 : Covers 4 5 2 28 1 T4_5 :=
  covers_next cover3_4 good4_4 (by omega) (by intros; omega)

theorem good4_5 : ∀ k < 9, Good 4 5 2 28 13 T4_6 (T3_5.get k) := by
  have l0 : D4_5_0.length = 9 := by decide +kernel
  have c0 := runLow_sound (by norm_num) D4_5_0 0 C4_5_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem cover4_6 : Covers 4 6 2 28 13 T4_6 :=
  covers_next cover3_5 good4_5 (by omega) (by intros; omega)

theorem good4_6 : ∀ k < 52, Good 4 6 2 28 111 T4_7 (T3_6.get k) := by
  have l0 : D4_6_0.length = 52 := by decide +kernel
  have c0 := runLow_sound (by norm_num) D4_6_0 0 C4_6_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem cover4_7 : Covers 4 7 2 28 111 T4_7 :=
  covers_next cover3_6 good4_6 (by omega) (by intros; omega)

theorem good4_7 : ∀ k < 208, Good 4 7 2 28 563 T4_8 (T3_7.get k) := by
  have l0 : D4_7_0.length = 208 := by decide +kernel
  have c0 := runLow_sound (by norm_num) D4_7_0 0 C4_7_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem cover4_8 : Covers 4 8 2 28 563 T4_8 :=
  covers_next cover3_7 good4_7 (by omega) (by intros; omega)

theorem good4_8 : ∀ k < 433, Good 4 8 2 28 1069 T4_9 (T3_8.get k) := by
  have l0 : D4_8_0.length = 70 := by decide +kernel
  have c0 := runLow_sound (by norm_num) D4_8_0 0 C4_8_0
  have l1 : D4_8_1.length = 14 := by decide +kernel
  have c1 := runLow_sound (by norm_num) D4_8_1 70 C4_8_1
  have l2 : D4_8_2.length = 3 := by decide +kernel
  have c2 := runLow_sound (by norm_num) D4_8_2 84 C4_8_2
  have l3 : D4_8_3.length = 43 := by decide +kernel
  have c3 := runLow_sound (by norm_num) D4_8_3 87 C4_8_3
  have l4 : D4_8_4.length = 119 := by decide +kernel
  have c4 := runLow_sound (by norm_num) D4_8_4 130 C4_8_4
  have l5 : D4_8_5.length = 70 := by decide +kernel
  have c5 := runLow_sound (by norm_num) D4_8_5 249 C4_8_5
  have l6 : D4_8_6.length = 24 := by decide +kernel
  have c6 := runLow_sound (by norm_num) D4_8_6 319 C4_8_6
  have l7 : D4_8_7.length = 90 := by decide +kernel
  have c7 := runLow_sound (by norm_num) D4_8_7 343 C4_8_7
  intro k hk
  rcases Nat.lt_or_ge k 70 with h | h
  · exact c0 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 84 with h | h
  · exact c1 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 87 with h | h
  · exact c2 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 130 with h | h
  · exact c3 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 249 with h | h
  · exact c4 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 319 with h | h
  · exact c5 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 343 with h | h
  · exact c6 k (by omega) (by omega)
  exact c7 k (by omega) (by omega)

theorem cover4_9 : Covers 4 9 2 28 1069 T4_9 :=
  covers_next cover3_8 good4_8 (by omega) (by intros; omega)

theorem good5_5 : ∀ k < 1, Good 5 5 3 36 1 T5_6 (T4_5.get k) := by
  have l0 : D5_5_0.length = 1 := by decide +kernel
  have c0 := runLow_sound (by norm_num) D5_5_0 0 C5_5_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem cover5_6 : Covers 5 6 3 36 1 T5_6 :=
  covers_next cover4_5 good5_5 (by omega) (by intros; omega)

theorem good5_6 : ∀ k < 13, Good 5 6 3 36 14 T5_7 (T4_6.get k) := by
  have l0 : D5_6_0.length = 13 := by decide +kernel
  have c0 := runLow_sound (by norm_num) D5_6_0 0 C5_6_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem cover5_7 : Covers 5 7 3 36 14 T5_7 :=
  covers_next cover4_6 good5_6 (by omega) (by intros; omega)

theorem good5_7 : ∀ k < 111, Good 5 7 3 36 131 T5_8 (T4_7.get k) := by
  have l0 : D5_7_0.length = 111 := by decide +kernel
  have c0 := runLow_sound (by norm_num) D5_7_0 0 C5_7_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem cover5_8 : Covers 5 8 3 36 131 T5_8 :=
  covers_next cover4_7 good5_7 (by omega) (by intros; omega)

theorem good5_8 : ∀ k < 563, Good 5 8 3 36 507 T5_9 (T4_8.get k) := by
  have l0 : D5_8_0.length = 367 := by decide +kernel
  have c0 := runLow_sound (by norm_num) D5_8_0 0 C5_8_0
  have l1 : D5_8_1.length = 196 := by decide +kernel
  have c1 := runLow_sound (by norm_num) D5_8_1 367 C5_8_1
  intro k hk
  rcases Nat.lt_or_ge k 367 with h | h
  · exact c0 k (by omega) (by omega)
  exact c1 k (by omega) (by omega)

theorem cover5_9 : Covers 5 9 3 36 507 T5_9 :=
  covers_next cover4_8 good5_8 (by omega) (by intros; omega)

theorem good5_9 : ∀ k < 1069, Good 5 9 3 36 488 T5_10 (T4_9.get k) := by
  have l0 : D5_9_0.length = 268 := by decide +kernel
  have c0 := runLow_sound (by norm_num) D5_9_0 0 C5_9_0
  have l1 : D5_9_1.length = 124 := by decide +kernel
  have c1 := runLow_sound (by norm_num) D5_9_1 268 C5_9_1
  have l2 : D5_9_2.length = 93 := by decide +kernel
  have c2 := runLow_sound (by norm_num) D5_9_2 392 C5_9_2
  have l3 : D5_9_3.length = 164 := by decide +kernel
  have c3 := runLow_sound (by norm_num) D5_9_3 485 C5_9_3
  have l4 : D5_9_4.length = 420 := by decide +kernel
  have c4 := runLow_sound (by norm_num) D5_9_4 649 C5_9_4
  intro k hk
  rcases Nat.lt_or_ge k 268 with h | h
  · exact c0 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 392 with h | h
  · exact c1 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 485 with h | h
  · exact c2 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 649 with h | h
  · exact c3 k (by omega) (by omega)
  exact c4 k (by omega) (by omega)

theorem cover5_10 : Covers 5 10 3 36 488 T5_10 :=
  covers_next cover4_9 good5_9 (by omega) (by intros; omega)

theorem good6_6 : ∀ k < 1, Good 6 6 4 46 1 T6_7 (T5_6.get k) := by
  have l0 : D6_6_0.length = 1 := by decide +kernel
  have c0 := runLow_sound (by norm_num) D6_6_0 0 C6_6_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem cover6_7 : Covers 6 7 4 46 1 T6_7 :=
  covers_next cover5_6 good6_6 (by omega) (by intros; omega)

theorem good6_7 : ∀ k < 14, Good 6 7 4 46 11 T6_8 (T5_7.get k) := by
  have l0 : D6_7_0.length = 14 := by decide +kernel
  have c0 := runLow_sound (by norm_num) D6_7_0 0 C6_7_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem cover6_8 : Covers 6 8 4 46 11 T6_8 :=
  covers_next cover5_7 good6_7 (by omega) (by intros; omega)

theorem good6_8 : ∀ k < 131, Good 6 8 4 46 85 T6_9 (T5_8.get k) := by
  have l0 : D6_8_0.length = 131 := by decide +kernel
  have c0 := runLow_sound (by norm_num) D6_8_0 0 C6_8_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem cover6_9 : Covers 6 9 4 46 85 T6_9 :=
  covers_next cover5_8 good6_8 (by omega) (by intros; omega)

theorem good6_9 : ∀ k < 507, Good 6 9 4 46 147 T6_10 (T5_9.get k) := by
  have l0 : D6_9_0.length = 402 := by decide +kernel
  have c0 := runLow_sound (by norm_num) D6_9_0 0 C6_9_0
  have l1 : D6_9_1.length = 105 := by decide +kernel
  have c1 := runLow_sound (by norm_num) D6_9_1 402 C6_9_1
  intro k hk
  rcases Nat.lt_or_ge k 402 with h | h
  · exact c0 k (by omega) (by omega)
  exact c1 k (by omega) (by omega)

theorem cover6_10 : Covers 6 10 4 46 147 T6_10 :=
  covers_next cover5_9 good6_9 (by omega) (by intros; omega)

theorem good6_10 : ∀ k < 488, Good 6 10 4 46 39 T6_11 (T5_10.get k) := by
  have l0 : D6_10_0.length = 488 := by decide +kernel
  have c0 := runLow_sound (by norm_num) D6_10_0 0 C6_10_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem cover6_11 : Covers 6 11 4 46 39 T6_11 :=
  covers_next cover5_10 good6_10 (by omega) (by intros; omega)

noncomputable def L6 : Lists where
  N := fun n => match n with
    | 7 => 1
    | 8 => 11
    | 9 => 85
    | 10 => 147
    | 11 => 39
    | 12 => 0
    | _ => 0
  T := fun n => match n with
    | 7 => T6_7
    | 8 => T6_8
    | 9 => T6_9
    | 10 => T6_10
    | 11 => T6_11
    | 12 => T6_12
    | _ => .leaf 0

theorem full6 : Full 6 23 L6.has := by
  intro n G hG h4 ht
  refine Or.inl ?_
  have h1 := hG.size (by norm_num)
  have h2 : ∑ _i : Fin n, 4 ≤ tot G := Finset.sum_le_sum fun i _ => h4 i
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at h2
  have h3 : n ≤ 11 := by omega
  interval_cases n
  · exact cover6_7 G hG h4 ht
  · exact cover6_8 G hG h4 ht
  · exact cover6_9 G hG h4 ht
  · exact cover6_10 G hG h4 ht
  · exact cover6_11 G hG h4 ht

#print axioms full6
end ContactProofs.Search
