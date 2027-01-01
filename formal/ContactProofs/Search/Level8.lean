/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Level7
import ContactProofs.Search.Data.C8_8_0
import ContactProofs.Search.Data.C8_9_0
import ContactProofs.Search.Data.C8_10_0
import ContactProofs.Search.Data.C8_11_0
import ContactProofs.Search.Data.C8_11_1
import ContactProofs.Search.Data.C8_11_2
import ContactProofs.Search.Data.C8_12_0
import ContactProofs.Search.Data.C8_12_1
import ContactProofs.Search.Data.C8_12_2
import ContactProofs.Search.Data.C8_12_3
import ContactProofs.Search.Data.C8_12_4
import ContactProofs.Search.Data.C8_12_5
import ContactProofs.Search.Data.C8_12_6
import ContactProofs.Search.Data.C8_13_0
import ContactProofs.Search.Data.C8_13_1
import ContactProofs.Search.Data.C8_13_2
import ContactProofs.Search.Data.C8_13_3
import ContactProofs.Search.Data.C8_13_4
import ContactProofs.Search.Data.C8_13_5
import ContactProofs.Search.Data.C8_13_6
import ContactProofs.Search.Data.C8_13_7
import ContactProofs.Search.Data.C8_13_8
import ContactProofs.Search.Data.C8_13_9
import ContactProofs.Search.Data.C8_13_10
import ContactProofs.Search.Data.C8_13_11
import ContactProofs.Search.Data.C8_13_12
import ContactProofs.Search.Data.C8_14_0
import ContactProofs.Search.Data.C8_14_1
import ContactProofs.Search.Data.C8_14_2
import ContactProofs.Search.Data.C8_14_3
import ContactProofs.Search.Data.C8_14_4
import ContactProofs.Search.Data.C8_14_5
import ContactProofs.Search.Data.C8_14_6
import ContactProofs.Search.Data.C8_14_7
import ContactProofs.Search.Data.C8_14_8
import ContactProofs.Search.Data.C8_14_9
import ContactProofs.Search.Data.C8_14_10
import ContactProofs.Search.Data.C8_14_11
import ContactProofs.Search.Data.C8_14_12
import ContactProofs.Search.Data.C8_15_0
import ContactProofs.Search.Data.T8

/-! # All graphs at level 8 -/

namespace ContactProofs.Search

noncomputable def L8 : Lists where
  N := fun n => match n with
    | 10 => 1
    | 11 => 10
    | 12 => 25
    | 13 => 38
    | 14 => 110
    | 15 => 46
    | 16 => 2
    | 17 => 0
    | _ => 0
  T := fun n => match n with
    | 10 => T8_10
    | 11 => T8_11
    | 12 => T8_12
    | 13 => T8_13
    | 14 => T8_14
    | 15 => T8_15
    | 16 => T8_16
    | 17 => T8_17
    | _ => .leaf 0

theorem safe8_15 : ∀ k < 245, Safe 8 33 L8.has 15 (T7_15.get k) := by
  have l0 : D8_15_0.length = 245 := by decide +kernel
  have c0 := runNodes_sound (L := L8.has) (by norm_num) (by norm_num) (fun _ h => h)
    (fun k h => absurd h (Nat.not_lt_zero k)) D8_15_0 0 C8_15_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem safe8_14 : ∀ k < 5421, Safe 8 33 L8.has 14 (T7_14.get k) := by
  have l0 : D8_14_0.length = 50 := by decide +kernel
  have c0 := runNodes_sound (L := L8.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe8_15) D8_14_0 0 C8_14_0
  have l1 : D8_14_1.length = 28 := by decide +kernel
  have c1 := runNodes_sound (L := L8.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe8_15) D8_14_1 50 C8_14_1
  have l2 : D8_14_2.length = 41 := by decide +kernel
  have c2 := runNodes_sound (L := L8.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe8_15) D8_14_2 78 C8_14_2
  have l3 : D8_14_3.length = 54 := by decide +kernel
  have c3 := runNodes_sound (L := L8.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe8_15) D8_14_3 119 C8_14_3
  have l4 : D8_14_4.length = 96 := by decide +kernel
  have c4 := runNodes_sound (L := L8.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe8_15) D8_14_4 173 C8_14_4
  have l5 : D8_14_5.length = 126 := by decide +kernel
  have c5 := runNodes_sound (L := L8.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe8_15) D8_14_5 269 C8_14_5
  have l6 : D8_14_6.length = 172 := by decide +kernel
  have c6 := runNodes_sound (L := L8.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe8_15) D8_14_6 395 C8_14_6
  have l7 : D8_14_7.length = 79 := by decide +kernel
  have c7 := runNodes_sound (L := L8.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe8_15) D8_14_7 567 C8_14_7
  have l8 : D8_14_8.length = 70 := by decide +kernel
  have c8 := runNodes_sound (L := L8.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe8_15) D8_14_8 646 C8_14_8
  have l9 : D8_14_9.length = 1373 := by decide +kernel
  have c9 := runNodes_sound (L := L8.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe8_15) D8_14_9 716 C8_14_9
  have l10 : D8_14_10.length = 1759 := by decide +kernel
  have c10 := runNodes_sound (L := L8.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe8_15) D8_14_10 2089 C8_14_10
  have l11 : D8_14_11.length = 1236 := by decide +kernel
  have c11 := runNodes_sound (L := L8.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe8_15) D8_14_11 3848 C8_14_11
  have l12 : D8_14_12.length = 337 := by decide +kernel
  have c12 := runNodes_sound (L := L8.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe8_15) D8_14_12 5084 C8_14_12
  intro k hk
  rcases Nat.lt_or_ge k 50 with h | h
  · exact c0 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 78 with h | h
  · exact c1 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 119 with h | h
  · exact c2 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 173 with h | h
  · exact c3 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 269 with h | h
  · exact c4 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 395 with h | h
  · exact c5 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 567 with h | h
  · exact c6 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 646 with h | h
  · exact c7 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 716 with h | h
  · exact c8 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 2089 with h | h
  · exact c9 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 3848 with h | h
  · exact c10 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 5084 with h | h
  · exact c11 k (by omega) (by omega)
  exact c12 k (by omega) (by omega)

theorem safe8_13 : ∀ k < 7709, Safe 8 33 L8.has 13 (T7_13.get k) := by
  have l0 : D8_13_0.length = 73 := by decide +kernel
  have c0 := runNodes_sound (L := L8.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe8_14) D8_13_0 0 C8_13_0
  have l1 : D8_13_1.length = 36 := by decide +kernel
  have c1 := runNodes_sound (L := L8.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe8_14) D8_13_1 73 C8_13_1
  have l2 : D8_13_2.length = 104 := by decide +kernel
  have c2 := runNodes_sound (L := L8.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe8_14) D8_13_2 109 C8_13_2
  have l3 : D8_13_3.length = 181 := by decide +kernel
  have c3 := runNodes_sound (L := L8.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe8_14) D8_13_3 213 C8_13_3
  have l4 : D8_13_4.length = 222 := by decide +kernel
  have c4 := runNodes_sound (L := L8.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe8_14) D8_13_4 394 C8_13_4
  have l5 : D8_13_5.length = 1017 := by decide +kernel
  have c5 := runNodes_sound (L := L8.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe8_14) D8_13_5 616 C8_13_5
  have l6 : D8_13_6.length = 900 := by decide +kernel
  have c6 := runNodes_sound (L := L8.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe8_14) D8_13_6 1633 C8_13_6
  have l7 : D8_13_7.length = 1196 := by decide +kernel
  have c7 := runNodes_sound (L := L8.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe8_14) D8_13_7 2533 C8_13_7
  have l8 : D8_13_8.length = 1547 := by decide +kernel
  have c8 := runNodes_sound (L := L8.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe8_14) D8_13_8 3729 C8_13_8
  have l9 : D8_13_9.length = 1005 := by decide +kernel
  have c9 := runNodes_sound (L := L8.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe8_14) D8_13_9 5276 C8_13_9
  have l10 : D8_13_10.length = 1048 := by decide +kernel
  have c10 := runNodes_sound (L := L8.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe8_14) D8_13_10 6281 C8_13_10
  have l11 : D8_13_11.length = 200 := by decide +kernel
  have c11 := runNodes_sound (L := L8.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe8_14) D8_13_11 7329 C8_13_11
  have l12 : D8_13_12.length = 180 := by decide +kernel
  have c12 := runNodes_sound (L := L8.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe8_14) D8_13_12 7529 C8_13_12
  intro k hk
  rcases Nat.lt_or_ge k 73 with h | h
  · exact c0 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 109 with h | h
  · exact c1 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 213 with h | h
  · exact c2 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 394 with h | h
  · exact c3 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 616 with h | h
  · exact c4 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 1633 with h | h
  · exact c5 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 2533 with h | h
  · exact c6 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 3729 with h | h
  · exact c7 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 5276 with h | h
  · exact c8 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 6281 with h | h
  · exact c9 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 7329 with h | h
  · exact c10 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 7529 with h | h
  · exact c11 k (by omega) (by omega)
  exact c12 k (by omega) (by omega)

theorem safe8_12 : ∀ k < 4114, Safe 8 33 L8.has 12 (T7_12.get k) := by
  have l0 : D8_12_0.length = 187 := by decide +kernel
  have c0 := runNodes_sound (L := L8.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe8_13) D8_12_0 0 C8_12_0
  have l1 : D8_12_1.length = 668 := by decide +kernel
  have c1 := runNodes_sound (L := L8.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe8_13) D8_12_1 187 C8_12_1
  have l2 : D8_12_2.length = 512 := by decide +kernel
  have c2 := runNodes_sound (L := L8.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe8_13) D8_12_2 855 C8_12_2
  have l3 : D8_12_3.length = 813 := by decide +kernel
  have c3 := runNodes_sound (L := L8.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe8_13) D8_12_3 1367 C8_12_3
  have l4 : D8_12_4.length = 781 := by decide +kernel
  have c4 := runNodes_sound (L := L8.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe8_13) D8_12_4 2180 C8_12_4
  have l5 : D8_12_5.length = 884 := by decide +kernel
  have c5 := runNodes_sound (L := L8.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe8_13) D8_12_5 2961 C8_12_5
  have l6 : D8_12_6.length = 269 := by decide +kernel
  have c6 := runNodes_sound (L := L8.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe8_13) D8_12_6 3845 C8_12_6
  intro k hk
  rcases Nat.lt_or_ge k 187 with h | h
  · exact c0 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 855 with h | h
  · exact c1 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 1367 with h | h
  · exact c2 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 2180 with h | h
  · exact c3 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 2961 with h | h
  · exact c4 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 3845 with h | h
  · exact c5 k (by omega) (by omega)
  exact c6 k (by omega) (by omega)

theorem safe8_11 : ∀ k < 1131, Safe 8 33 L8.has 11 (T7_11.get k) := by
  have l0 : D8_11_0.length = 463 := by decide +kernel
  have c0 := runNodes_sound (L := L8.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe8_12) D8_11_0 0 C8_11_0
  have l1 : D8_11_1.length = 523 := by decide +kernel
  have c1 := runNodes_sound (L := L8.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe8_12) D8_11_1 463 C8_11_1
  have l2 : D8_11_2.length = 145 := by decide +kernel
  have c2 := runNodes_sound (L := L8.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe8_12) D8_11_2 986 C8_11_2
  intro k hk
  rcases Nat.lt_or_ge k 463 with h | h
  · exact c0 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 986 with h | h
  · exact c1 k (by omega) (by omega)
  exact c2 k (by omega) (by omega)

theorem safe8_10 : ∀ k < 128, Safe 8 33 L8.has 10 (T7_10.get k) := by
  have l0 : D8_10_0.length = 128 := by decide +kernel
  have c0 := runNodes_sound (L := L8.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe8_11) D8_10_0 0 C8_10_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem safe8_9 : ∀ k < 6, Safe 8 33 L8.has 9 (T7_9.get k) := by
  have l0 : D8_9_0.length = 6 := by decide +kernel
  have c0 := runNodes_sound (L := L8.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe8_10) D8_9_0 0 C8_9_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem safe8_8 : ∀ k < 1, Safe 8 33 L8.has 8 (T7_8.get k) := by
  have l0 : D8_8_0.length = 1 := by decide +kernel
  have c0 := runNodes_sound (L := L8.has) (by norm_num) (by norm_num) (fun _ h => by obtain ⟨k,hk,_⟩ := h; exact absurd hk (Nat.not_lt_zero k))
    (safe8_9) D8_8_0 0 C8_8_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem many8_10 : many 10 66 1 T8_10 = true := by decide +kernel
theorem many8_11 : many 11 66 10 T8_11 = true := by decide +kernel
theorem many8_12 : many 12 66 25 T8_12 = true := by decide +kernel
theorem many8_13 : many 13 66 38 T8_13 = true := by decide +kernel
theorem many8_14 : many 14 66 110 T8_14 = true := by decide +kernel
theorem many8_15 : many 15 66 46 T8_15 = true := by decide +kernel
theorem many8_16 : many 16 66 2 T8_16 = true := by decide +kernel

theorem full8 : Full 8 33 L8.has := by
  refine full_next (by norm_num) (by norm_num) full7 ?_ ?_
  · intro n g hg
    have hg0 := hg
    obtain ⟨k,hk,_⟩ := hg0
    change k < L8.N n at hk
    unfold L8 at hk
    dsimp only at hk
    split at hk
    · exact many_sound (by norm_num) many8_10 hg
    · exact many_sound (by norm_num) many8_11 hg
    · exact many_sound (by norm_num) many8_12 hg
    · exact many_sound (by norm_num) many8_13 hg
    · exact many_sound (by norm_num) many8_14 hg
    · exact many_sound (by norm_num) many8_15 hg
    · exact many_sound (by norm_num) many8_16 hg
    · exact absurd hk (Nat.not_lt_zero k)
    · exact absurd hk (Nat.not_lt_zero k)
  · intro n k hk
    unfold L7 at hk
    dsimp only at hk
    split at hk
    · exact safe8_8 k (by omega)
    · exact safe8_9 k (by omega)
    · exact safe8_10 k (by omega)
    · exact safe8_11 k (by omega)
    · exact safe8_12 k (by omega)
    · exact safe8_13 k (by omega)
    · exact safe8_14 k (by omega)
    · exact safe8_15 k (by omega)
    · exact absurd hk (Nat.not_lt_zero k)

#print axioms full8
end ContactProofs.Search
