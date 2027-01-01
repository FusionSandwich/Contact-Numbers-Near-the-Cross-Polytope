/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Level6
import ContactProofs.Search.Data.C7_7_0
import ContactProofs.Search.Data.C7_8_0
import ContactProofs.Search.Data.C7_9_0
import ContactProofs.Search.Data.C7_9_1
import ContactProofs.Search.Data.C7_10_0
import ContactProofs.Search.Data.C7_10_1
import ContactProofs.Search.Data.C7_10_2
import ContactProofs.Search.Data.C7_10_3
import ContactProofs.Search.Data.C7_10_4
import ContactProofs.Search.Data.C7_11_0
import ContactProofs.Search.Data.C7_11_1
import ContactProofs.Search.Data.C7_11_2
import ContactProofs.Search.Data.C7_11_3
import ContactProofs.Search.Data.C7_11_4
import ContactProofs.Search.Data.C7_11_5
import ContactProofs.Search.Data.C7_11_6
import ContactProofs.Search.Data.C7_11_7
import ContactProofs.Search.Data.C7_12_0
import ContactProofs.Search.Data.C7_12_1
import ContactProofs.Search.Data.C7_12_2
import ContactProofs.Search.Data.C7_12_3
import ContactProofs.Search.Data.C7_12_4
import ContactProofs.Search.Data.T7

/-! # All graphs at level 7 -/

namespace ContactProofs.Search

noncomputable def L7 : Lists where
  N := fun n => match n with
    | 8 => 1
    | 9 => 5
    | 10 => 69
    | 11 => 180
    | 12 => 166
    | 13 => 107
    | 14 => 0
    | 15 => 0
    | _ => 0
  T := fun n => match n with
    | 8 => T7_8
    | 9 => T7_9
    | 10 => T7_10
    | 11 => T7_11
    | 12 => T7_12
    | 13 => T7_13
    | 14 => T7_14
    | 15 => T7_15
    | _ => .leaf 0

theorem safe7_12 : ∀ k < 2962, Safe 7 28 L7.has 12 (T6_12.get k) := by
  have l0 : D7_12_0.length = 438 := by decide +kernel
  have c0 := runNodes_sound (L := L7.has) (by norm_num) (by norm_num) (fun _ h => h)
    (fun k h => absurd h (Nat.not_lt_zero k)) D7_12_0 0 C7_12_0
  have l1 : D7_12_1.length = 603 := by decide +kernel
  have c1 := runNodes_sound (L := L7.has) (by norm_num) (by norm_num) (fun _ h => h)
    (fun k h => absurd h (Nat.not_lt_zero k)) D7_12_1 438 C7_12_1
  have l2 : D7_12_2.length = 563 := by decide +kernel
  have c2 := runNodes_sound (L := L7.has) (by norm_num) (by norm_num) (fun _ h => h)
    (fun k h => absurd h (Nat.not_lt_zero k)) D7_12_2 1041 C7_12_2
  have l3 : D7_12_3.length = 1247 := by decide +kernel
  have c3 := runNodes_sound (L := L7.has) (by norm_num) (by norm_num) (fun _ h => h)
    (fun k h => absurd h (Nat.not_lt_zero k)) D7_12_3 1604 C7_12_3
  have l4 : D7_12_4.length = 111 := by decide +kernel
  have c4 := runNodes_sound (L := L7.has) (by norm_num) (by norm_num) (fun _ h => h)
    (fun k h => absurd h (Nat.not_lt_zero k)) D7_12_4 2851 C7_12_4
  intro k hk
  rcases Nat.lt_or_ge k 438 with h | h
  · exact c0 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 1041 with h | h
  · exact c1 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 1604 with h | h
  · exact c2 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 2851 with h | h
  · exact c3 k (by omega) (by omega)
  exact c4 k (by omega) (by omega)

theorem safe7_11 : ∀ k < 5660, Safe 7 28 L7.has 11 (T6_11.get k) := by
  have l0 : D7_11_0.length = 61 := by decide +kernel
  have c0 := runNodes_sound (L := L7.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe7_12) D7_11_0 0 C7_11_0
  have l1 : D7_11_1.length = 354 := by decide +kernel
  have c1 := runNodes_sound (L := L7.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe7_12) D7_11_1 61 C7_11_1
  have l2 : D7_11_2.length = 696 := by decide +kernel
  have c2 := runNodes_sound (L := L7.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe7_12) D7_11_2 415 C7_11_2
  have l3 : D7_11_3.length = 737 := by decide +kernel
  have c3 := runNodes_sound (L := L7.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe7_12) D7_11_3 1111 C7_11_3
  have l4 : D7_11_4.length = 701 := by decide +kernel
  have c4 := runNodes_sound (L := L7.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe7_12) D7_11_4 1848 C7_11_4
  have l5 : D7_11_5.length = 1495 := by decide +kernel
  have c5 := runNodes_sound (L := L7.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe7_12) D7_11_5 2549 C7_11_5
  have l6 : D7_11_6.length = 1614 := by decide +kernel
  have c6 := runNodes_sound (L := L7.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe7_12) D7_11_6 4044 C7_11_6
  have l7 : D7_11_7.length = 2 := by decide +kernel
  have c7 := runNodes_sound (L := L7.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe7_12) D7_11_7 5658 C7_11_7
  intro k hk
  rcases Nat.lt_or_ge k 61 with h | h
  · exact c0 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 415 with h | h
  · exact c1 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 1111 with h | h
  · exact c2 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 1848 with h | h
  · exact c3 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 2549 with h | h
  · exact c4 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 4044 with h | h
  · exact c5 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 5658 with h | h
  · exact c6 k (by omega) (by omega)
  exact c7 k (by omega) (by omega)

theorem safe7_10 : ∀ k < 2248, Safe 7 28 L7.has 10 (T6_10.get k) := by
  have l0 : D7_10_0.length = 494 := by decide +kernel
  have c0 := runNodes_sound (L := L7.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe7_11) D7_10_0 0 C7_10_0
  have l1 : D7_10_1.length = 388 := by decide +kernel
  have c1 := runNodes_sound (L := L7.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe7_11) D7_10_1 494 C7_10_1
  have l2 : D7_10_2.length = 556 := by decide +kernel
  have c2 := runNodes_sound (L := L7.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe7_11) D7_10_2 882 C7_10_2
  have l3 : D7_10_3.length = 542 := by decide +kernel
  have c3 := runNodes_sound (L := L7.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe7_11) D7_10_3 1438 C7_10_3
  have l4 : D7_10_4.length = 268 := by decide +kernel
  have c4 := runNodes_sound (L := L7.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe7_11) D7_10_4 1980 C7_10_4
  intro k hk
  rcases Nat.lt_or_ge k 494 with h | h
  · exact c0 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 882 with h | h
  · exact c1 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 1438 with h | h
  · exact c2 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 1980 with h | h
  · exact c3 k (by omega) (by omega)
  exact c4 k (by omega) (by omega)

theorem safe7_9 : ∀ k < 256, Safe 7 28 L7.has 9 (T6_9.get k) := by
  have l0 : D7_9_0.length = 254 := by decide +kernel
  have c0 := runNodes_sound (L := L7.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe7_10) D7_9_0 0 C7_9_0
  have l1 : D7_9_1.length = 2 := by decide +kernel
  have c1 := runNodes_sound (L := L7.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe7_10) D7_9_1 254 C7_9_1
  intro k hk
  rcases Nat.lt_or_ge k 254 with h | h
  · exact c0 k (by omega) (by omega)
  exact c1 k (by omega) (by omega)

theorem safe7_8 : ∀ k < 15, Safe 7 28 L7.has 8 (T6_8.get k) := by
  have l0 : D7_8_0.length = 15 := by decide +kernel
  have c0 := runNodes_sound (L := L7.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe7_9) D7_8_0 0 C7_8_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem safe7_7 : ∀ k < 1, Safe 7 28 L7.has 7 (T6_7.get k) := by
  have l0 : D7_7_0.length = 1 := by decide +kernel
  have c0 := runNodes_sound (L := L7.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe7_8) D7_7_0 0 C7_7_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem many7_8 : many 8 56 1 T7_8 = true := by decide +kernel
theorem many7_9 : many 9 56 5 T7_9 = true := by decide +kernel
theorem many7_10 : many 10 56 69 T7_10 = true := by decide +kernel
theorem many7_11 : many 11 56 180 T7_11 = true := by decide +kernel
theorem many7_12 : many 12 56 166 T7_12 = true := by decide +kernel
theorem many7_13 : many 13 56 107 T7_13 = true := by decide +kernel

theorem full7 : Full 7 28 L7.has := by
  refine full_next (by norm_num) (by norm_num) full6 ?_ ?_
  · intro n g hg
    have hg0 := hg
    obtain ⟨k,hk,_⟩ := hg0
    change k < L7.N n at hk
    unfold L7 at hk
    dsimp only at hk
    split at hk
    · exact many_sound (by norm_num) many7_8 hg
    · exact many_sound (by norm_num) many7_9 hg
    · exact many_sound (by norm_num) many7_10 hg
    · exact many_sound (by norm_num) many7_11 hg
    · exact many_sound (by norm_num) many7_12 hg
    · exact many_sound (by norm_num) many7_13 hg
    · exact absurd hk (Nat.not_lt_zero k)
    · exact absurd hk (Nat.not_lt_zero k)
    · exact absurd hk (Nat.not_lt_zero k)
  · intro n k hk
    unfold L6 at hk
    dsimp only at hk
    split at hk
    · exact safe7_7 k (by omega)
    · exact safe7_8 k (by omega)
    · exact safe7_9 k (by omega)
    · exact safe7_10 k (by omega)
    · exact safe7_11 k (by omega)
    · exact safe7_12 k (by omega)
    · exact absurd hk (Nat.not_lt_zero k)

#print axioms full7
end ContactProofs.Search
