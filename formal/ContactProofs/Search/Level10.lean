/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Level9
import ContactProofs.Search.Data.C10_14_0
import ContactProofs.Search.Data.C10_15_0
import ContactProofs.Search.Data.C10_15_1
import ContactProofs.Search.Data.C10_15_2
import ContactProofs.Search.Data.C10_16_0
import ContactProofs.Search.Data.C10_17_0
import ContactProofs.Search.Data.C10_18_0
import ContactProofs.Search.Data.C10_19_0
import ContactProofs.Search.Data.C10_20_0
import ContactProofs.Search.Data.T10

/-! # All graphs at level 10 -/

namespace ContactProofs.Search

noncomputable def L10 : Lists where
  N := fun n => match n with
    | 16 => 2
    | 17 => 1
    | 18 => 1
    | 19 => 0
    | 20 => 1
    | 21 => 0
    | 22 => 0
    | _ => 0
  T := fun n => match n with
    | 16 => T10_16
    | 17 => T10_17
    | 18 => T10_18
    | 19 => T10_19
    | 20 => T10_20
    | 21 => T10_21
    | 22 => T10_22
    | _ => .leaf 0

theorem safe10_20 : ∀ k < 1, Safe 10 43 L10.has 20 (T9_20.get k) := by
  have l0 : D10_20_0.length = 1 := by decide +kernel
  have c0 := runNodes_sound (L := L10.has) (by norm_num) (by norm_num) (fun _ h => by obtain ⟨k,hk,_⟩ := h; exact absurd hk (Nat.not_lt_zero k))
    (fun k h => absurd h (Nat.not_lt_zero k)) D10_20_0 0 C10_20_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem safe10_19 : ∀ k < 15, Safe 10 43 L10.has 19 (T9_19.get k) := by
  have l0 : D10_19_0.length = 15 := by decide +kernel
  have c0 := runNodes_sound (L := L10.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe10_20) D10_19_0 0 C10_19_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem safe10_18 : ∀ k < 47, Safe 10 43 L10.has 18 (T9_18.get k) := by
  have l0 : D10_18_0.length = 47 := by decide +kernel
  have c0 := runNodes_sound (L := L10.has) (by norm_num) (by norm_num) (fun _ h => by obtain ⟨k,hk,_⟩ := h; exact absurd hk (Nat.not_lt_zero k))
    (safe10_19) D10_18_0 0 C10_18_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem safe10_17 : ∀ k < 68, Safe 10 43 L10.has 17 (T9_17.get k) := by
  have l0 : D10_17_0.length = 68 := by decide +kernel
  have c0 := runNodes_sound (L := L10.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe10_18) D10_17_0 0 C10_17_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem safe10_16 : ∀ k < 51, Safe 10 43 L10.has 16 (T9_16.get k) := by
  have l0 : D10_16_0.length = 51 := by decide +kernel
  have c0 := runNodes_sound (L := L10.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe10_17) D10_16_0 0 C10_16_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem safe10_15 : ∀ k < 16, Safe 10 43 L10.has 15 (T9_15.get k) := by
  have l0 : D10_15_0.length = 7 := by decide +kernel
  have c0 := runNodes_sound (L := L10.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe10_16) D10_15_0 0 C10_15_0
  have l1 : D10_15_1.length = 1 := by decide +kernel
  have c1 := runNodes_sound (L := L10.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe10_16) D10_15_1 7 C10_15_1
  have l2 : D10_15_2.length = 8 := by decide +kernel
  have c2 := runNodes_sound (L := L10.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe10_16) D10_15_2 8 C10_15_2
  intro k hk
  rcases Nat.lt_or_ge k 7 with h | h
  · exact c0 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 8 with h | h
  · exact c1 k (by omega) (by omega)
  exact c2 k (by omega) (by omega)

theorem safe10_14 : ∀ k < 1, Safe 10 43 L10.has 14 (T9_14.get k) := by
  have l0 : D10_14_0.length = 1 := by decide +kernel
  have c0 := runNodes_sound (L := L10.has) (by norm_num) (by norm_num) (fun _ h => by obtain ⟨k,hk,_⟩ := h; exact absurd hk (Nat.not_lt_zero k))
    (safe10_15) D10_14_0 0 C10_14_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem many10_16 : many 16 86 2 T10_16 = true := by decide +kernel
theorem many10_17 : many 17 86 1 T10_17 = true := by decide +kernel
theorem many10_18 : many 18 86 1 T10_18 = true := by decide +kernel
theorem many10_20 : many 20 86 1 T10_20 = true := by decide +kernel

theorem full10 : Full 10 43 L10.has := by
  refine full_next (by norm_num) (by norm_num) full9 ?_ ?_
  · intro n g hg
    have hg0 := hg
    obtain ⟨k,hk,_⟩ := hg0
    change k < L10.N n at hk
    unfold L10 at hk
    dsimp only at hk
    split at hk
    · exact many_sound (by norm_num) many10_16 hg
    · exact many_sound (by norm_num) many10_17 hg
    · exact many_sound (by norm_num) many10_18 hg
    · exact absurd hk (Nat.not_lt_zero k)
    · exact many_sound (by norm_num) many10_20 hg
    · exact absurd hk (Nat.not_lt_zero k)
    · exact absurd hk (Nat.not_lt_zero k)
    · exact absurd hk (Nat.not_lt_zero k)
  · intro n k hk
    unfold L9 at hk
    dsimp only at hk
    split at hk
    · exact safe10_14 k (by omega)
    · exact safe10_15 k (by omega)
    · exact safe10_16 k (by omega)
    · exact safe10_17 k (by omega)
    · exact safe10_18 k (by omega)
    · exact safe10_19 k (by omega)
    · exact safe10_20 k (by omega)
    · exact absurd hk (Nat.not_lt_zero k)

#print axioms full10
end ContactProofs.Search
