/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Level8
import ContactProofs.Search.Data.C9_10_0
import ContactProofs.Search.Data.C9_11_0
import ContactProofs.Search.Data.C9_12_0
import ContactProofs.Search.Data.C9_13_0
import ContactProofs.Search.Data.C9_14_0
import ContactProofs.Search.Data.C9_14_1
import ContactProofs.Search.Data.C9_14_2
import ContactProofs.Search.Data.C9_14_3
import ContactProofs.Search.Data.C9_14_4
import ContactProofs.Search.Data.C9_15_0
import ContactProofs.Search.Data.C9_15_1
import ContactProofs.Search.Data.C9_15_2
import ContactProofs.Search.Data.C9_15_3
import ContactProofs.Search.Data.C9_15_4
import ContactProofs.Search.Data.C9_15_5
import ContactProofs.Search.Data.C9_15_6
import ContactProofs.Search.Data.C9_16_0
import ContactProofs.Search.Data.C9_16_1
import ContactProofs.Search.Data.C9_16_2
import ContactProofs.Search.Data.C9_16_3
import ContactProofs.Search.Data.C9_16_4
import ContactProofs.Search.Data.C9_16_5
import ContactProofs.Search.Data.C9_17_0
import ContactProofs.Search.Data.T9

/-! # All graphs at level 9 -/

namespace ContactProofs.Search

noncomputable def L9 : Lists where
  N := fun n => match n with
    | 14 => 1
    | 15 => 11
    | 16 => 9
    | 17 => 4
    | 18 => 1
    | 19 => 0
    | 20 => 0
    | _ => 0
  T := fun n => match n with
    | 14 => T9_14
    | 15 => T9_15
    | 16 => T9_16
    | 17 => T9_17
    | 18 => T9_18
    | 19 => T9_19
    | 20 => T9_20
    | _ => .leaf 0

theorem safe9_17 : ∀ k < 185, Safe 9 38 L9.has 17 (T8_17.get k) := by
  have l0 : D9_17_0.length = 185 := by decide +kernel
  have c0 := runNodes_sound (L := L9.has) (by norm_num) (by norm_num) (fun _ h => h)
    (fun k h => absurd h (Nat.not_lt_zero k)) D9_17_0 0 C9_17_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem safe9_16 : ∀ k < 1190, Safe 9 38 L9.has 16 (T8_16.get k) := by
  have l0 : D9_16_0.length = 29 := by decide +kernel
  have c0 := runNodes_sound (L := L9.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe9_17) D9_16_0 0 C9_16_0
  have l1 : D9_16_1.length = 12 := by decide +kernel
  have c1 := runNodes_sound (L := L9.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe9_17) D9_16_1 29 C9_16_1
  have l2 : D9_16_2.length = 18 := by decide +kernel
  have c2 := runNodes_sound (L := L9.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe9_17) D9_16_2 41 C9_16_2
  have l3 : D9_16_3.length = 116 := by decide +kernel
  have c3 := runNodes_sound (L := L9.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe9_17) D9_16_3 59 C9_16_3
  have l4 : D9_16_4.length = 865 := by decide +kernel
  have c4 := runNodes_sound (L := L9.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe9_17) D9_16_4 175 C9_16_4
  have l5 : D9_16_5.length = 150 := by decide +kernel
  have c5 := runNodes_sound (L := L9.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe9_17) D9_16_5 1040 C9_16_5
  intro k hk
  rcases Nat.lt_or_ge k 29 with h | h
  · exact c0 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 41 with h | h
  · exact c1 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 59 with h | h
  · exact c2 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 175 with h | h
  · exact c3 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 1040 with h | h
  · exact c4 k (by omega) (by omega)
  exact c5 k (by omega) (by omega)

theorem safe9_15 : ∀ k < 1699, Safe 9 38 L9.has 15 (T8_15.get k) := by
  have l0 : D9_15_0.length = 22 := by decide +kernel
  have c0 := runNodes_sound (L := L9.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe9_16) D9_15_0 0 C9_15_0
  have l1 : D9_15_1.length = 124 := by decide +kernel
  have c1 := runNodes_sound (L := L9.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe9_16) D9_15_1 22 C9_15_1
  have l2 : D9_15_2.length = 113 := by decide +kernel
  have c2 := runNodes_sound (L := L9.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe9_16) D9_15_2 146 C9_15_2
  have l3 : D9_15_3.length = 241 := by decide +kernel
  have c3 := runNodes_sound (L := L9.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe9_16) D9_15_3 259 C9_15_3
  have l4 : D9_15_4.length = 588 := by decide +kernel
  have c4 := runNodes_sound (L := L9.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe9_16) D9_15_4 500 C9_15_4
  have l5 : D9_15_5.length = 477 := by decide +kernel
  have c5 := runNodes_sound (L := L9.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe9_16) D9_15_5 1088 C9_15_5
  have l6 : D9_15_6.length = 134 := by decide +kernel
  have c6 := runNodes_sound (L := L9.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe9_16) D9_15_6 1565 C9_15_6
  intro k hk
  rcases Nat.lt_or_ge k 22 with h | h
  · exact c0 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 146 with h | h
  · exact c1 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 259 with h | h
  · exact c2 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 500 with h | h
  · exact c3 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 1088 with h | h
  · exact c4 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 1565 with h | h
  · exact c5 k (by omega) (by omega)
  exact c6 k (by omega) (by omega)

theorem safe9_14 : ∀ k < 884, Safe 9 38 L9.has 14 (T8_14.get k) := by
  have l0 : D9_14_0.length = 82 := by decide +kernel
  have c0 := runNodes_sound (L := L9.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe9_15) D9_14_0 0 C9_14_0
  have l1 : D9_14_1.length = 81 := by decide +kernel
  have c1 := runNodes_sound (L := L9.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe9_15) D9_14_1 82 C9_14_1
  have l2 : D9_14_2.length = 456 := by decide +kernel
  have c2 := runNodes_sound (L := L9.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe9_15) D9_14_2 163 C9_14_2
  have l3 : D9_14_3.length = 27 := by decide +kernel
  have c3 := runNodes_sound (L := L9.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe9_15) D9_14_3 619 C9_14_3
  have l4 : D9_14_4.length = 238 := by decide +kernel
  have c4 := runNodes_sound (L := L9.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe9_15) D9_14_4 646 C9_14_4
  intro k hk
  rcases Nat.lt_or_ge k 82 with h | h
  · exact c0 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 163 with h | h
  · exact c1 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 619 with h | h
  · exact c2 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 646 with h | h
  · exact c3 k (by omega) (by omega)
  exact c4 k (by omega) (by omega)

theorem safe9_13 : ∀ k < 235, Safe 9 38 L9.has 13 (T8_13.get k) := by
  have l0 : D9_13_0.length = 235 := by decide +kernel
  have c0 := runNodes_sound (L := L9.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe9_14) D9_13_0 0 C9_13_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem safe9_12 : ∀ k < 68, Safe 9 38 L9.has 12 (T8_12.get k) := by
  have l0 : D9_12_0.length = 68 := by decide +kernel
  have c0 := runNodes_sound (L := L9.has) (by norm_num) (by norm_num) (fun _ h => by obtain ⟨k,hk,_⟩ := h; exact absurd hk (Nat.not_lt_zero k))
    (safe9_13) D9_12_0 0 C9_12_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem safe9_11 : ∀ k < 12, Safe 9 38 L9.has 11 (T8_11.get k) := by
  have l0 : D9_11_0.length = 12 := by decide +kernel
  have c0 := runNodes_sound (L := L9.has) (by norm_num) (by norm_num) (fun _ h => by obtain ⟨k,hk,_⟩ := h; exact absurd hk (Nat.not_lt_zero k))
    (safe9_12) D9_11_0 0 C9_11_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem safe9_10 : ∀ k < 1, Safe 9 38 L9.has 10 (T8_10.get k) := by
  have l0 : D9_10_0.length = 1 := by decide +kernel
  have c0 := runNodes_sound (L := L9.has) (by norm_num) (by norm_num) (fun _ h => by obtain ⟨k,hk,_⟩ := h; exact absurd hk (Nat.not_lt_zero k))
    (safe9_11) D9_10_0 0 C9_10_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem many9_14 : many 14 76 1 T9_14 = true := by decide +kernel
theorem many9_15 : many 15 76 11 T9_15 = true := by decide +kernel
theorem many9_16 : many 16 76 9 T9_16 = true := by decide +kernel
theorem many9_17 : many 17 76 4 T9_17 = true := by decide +kernel
theorem many9_18 : many 18 76 1 T9_18 = true := by decide +kernel

theorem full9 : Full 9 38 L9.has := by
  refine full_next (by norm_num) (by norm_num) full8 ?_ ?_
  · intro n g hg
    have hg0 := hg
    obtain ⟨k,hk,_⟩ := hg0
    change k < L9.N n at hk
    unfold L9 at hk
    dsimp only at hk
    split at hk
    · exact many_sound (by norm_num) many9_14 hg
    · exact many_sound (by norm_num) many9_15 hg
    · exact many_sound (by norm_num) many9_16 hg
    · exact many_sound (by norm_num) many9_17 hg
    · exact many_sound (by norm_num) many9_18 hg
    · exact absurd hk (Nat.not_lt_zero k)
    · exact absurd hk (Nat.not_lt_zero k)
    · exact absurd hk (Nat.not_lt_zero k)
  · intro n k hk
    unfold L8 at hk
    dsimp only at hk
    split at hk
    · exact safe9_10 k (by omega)
    · exact safe9_11 k (by omega)
    · exact safe9_12 k (by omega)
    · exact safe9_13 k (by omega)
    · exact safe9_14 k (by omega)
    · exact safe9_15 k (by omega)
    · exact safe9_16 k (by omega)
    · exact safe9_17 k (by omega)
    · exact absurd hk (Nat.not_lt_zero k)

#print axioms full9
end ContactProofs.Search
