/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Level10
import ContactProofs.Search.Data.C11_16_0
import ContactProofs.Search.Data.C11_16_1
import ContactProofs.Search.Data.C11_17_0
import ContactProofs.Search.Data.C11_18_0
import ContactProofs.Search.Data.C11_18_1
import ContactProofs.Search.Data.C11_19_0
import ContactProofs.Search.Data.C11_20_0
import ContactProofs.Search.Data.C11_20_1
import ContactProofs.Search.Data.C11_21_0
import ContactProofs.Search.Data.C11_22_0
import ContactProofs.Search.Data.T11

/-! # All graphs at level 11 -/

namespace ContactProofs.Search

noncomputable def L11 : Lists where
  N := fun n => match n with
    | 21 => 1
    | 22 => 0
    | 23 => 0
    | 24 => 0
    | 25 => 0
    | _ => 0
  T := fun n => match n with
    | 21 => T11_21
    | 22 => T11_22
    | 23 => T11_23
    | 24 => T11_24
    | 25 => T11_25
    | _ => .leaf 0

theorem safe11_22 : ∀ k < 1, Safe 11 48 L11.has 22 (T10_22.get k) := by
  have l0 : D11_22_0.length = 1 := by decide +kernel
  have c0 := runNodes_sound (L := L11.has) (by norm_num) (by norm_num) (fun _ h => by obtain ⟨k,hk,_⟩ := h; exact absurd hk (Nat.not_lt_zero k))
    (fun k h => absurd h (Nat.not_lt_zero k)) D11_22_0 0 C11_22_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem safe11_21 : ∀ k < 2, Safe 11 48 L11.has 21 (T10_21.get k) := by
  have l0 : D11_21_0.length = 2 := by decide +kernel
  have c0 := runNodes_sound (L := L11.has) (by norm_num) (by norm_num) (fun _ h => by obtain ⟨k,hk,_⟩ := h; exact absurd hk (Nat.not_lt_zero k))
    (safe11_22) D11_21_0 0 C11_21_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem safe11_20 : ∀ k < 4, Safe 11 48 L11.has 20 (T10_20.get k) := by
  have l0 : D11_20_0.length = 1 := by decide +kernel
  have c0 := runNodes_sound (L := L11.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe11_21) D11_20_0 0 C11_20_0
  have l1 : D11_20_1.length = 3 := by decide +kernel
  have c1 := runNodes_sound (L := L11.has) (by norm_num) (by norm_num) (fun _ h => h)
    (safe11_21) D11_20_1 1 C11_20_1
  intro k hk
  rcases Nat.lt_or_ge k 1 with h | h
  · exact c0 k (by omega) (by omega)
  exact c1 k (by omega) (by omega)

theorem safe11_19 : ∀ k < 3, Safe 11 48 L11.has 19 (T10_19.get k) := by
  have l0 : D11_19_0.length = 3 := by decide +kernel
  have c0 := runNodes_sound (L := L11.has) (by norm_num) (by norm_num) (fun _ h => by obtain ⟨k,hk,_⟩ := h; exact absurd hk (Nat.not_lt_zero k))
    (safe11_20) D11_19_0 0 C11_19_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem safe11_18 : ∀ k < 3, Safe 11 48 L11.has 18 (T10_18.get k) := by
  have l0 : D11_18_0.length = 1 := by decide +kernel
  have c0 := runNodes_sound (L := L11.has) (by norm_num) (by norm_num) (fun _ h => by obtain ⟨k,hk,_⟩ := h; exact absurd hk (Nat.not_lt_zero k))
    (safe11_19) D11_18_0 0 C11_18_0
  have l1 : D11_18_1.length = 2 := by decide +kernel
  have c1 := runNodes_sound (L := L11.has) (by norm_num) (by norm_num) (fun _ h => by obtain ⟨k,hk,_⟩ := h; exact absurd hk (Nat.not_lt_zero k))
    (safe11_19) D11_18_1 1 C11_18_1
  intro k hk
  rcases Nat.lt_or_ge k 1 with h | h
  · exact c0 k (by omega) (by omega)
  exact c1 k (by omega) (by omega)

theorem safe11_17 : ∀ k < 6, Safe 11 48 L11.has 17 (T10_17.get k) := by
  have l0 : D11_17_0.length = 6 := by decide +kernel
  have c0 := runNodes_sound (L := L11.has) (by norm_num) (by norm_num) (fun _ h => by obtain ⟨k,hk,_⟩ := h; exact absurd hk (Nat.not_lt_zero k))
    (safe11_18) D11_17_0 0 C11_17_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem safe11_16 : ∀ k < 2, Safe 11 48 L11.has 16 (T10_16.get k) := by
  have l0 : D11_16_0.length = 1 := by decide +kernel
  have c0 := runNodes_sound (L := L11.has) (by norm_num) (by norm_num) (fun _ h => by obtain ⟨k,hk,_⟩ := h; exact absurd hk (Nat.not_lt_zero k))
    (safe11_17) D11_16_0 0 C11_16_0
  have l1 : D11_16_1.length = 1 := by decide +kernel
  have c1 := runNodes_sound (L := L11.has) (by norm_num) (by norm_num) (fun _ h => by obtain ⟨k,hk,_⟩ := h; exact absurd hk (Nat.not_lt_zero k))
    (safe11_17) D11_16_1 1 C11_16_1
  intro k hk
  rcases Nat.lt_or_ge k 1 with h | h
  · exact c0 k (by omega) (by omega)
  exact c1 k (by omega) (by omega)

theorem many11_21 : many 21 96 1 T11_21 = true := by decide +kernel

theorem full11 : Full 11 48 L11.has := by
  refine full_next (by norm_num) (by norm_num) full10 ?_ ?_
  · intro n g hg
    have hg0 := hg
    obtain ⟨k,hk,_⟩ := hg0
    change k < L11.N n at hk
    unfold L11 at hk
    dsimp only at hk
    split at hk
    · exact many_sound (by norm_num) many11_21 hg
    · exact absurd hk (Nat.not_lt_zero k)
    · exact absurd hk (Nat.not_lt_zero k)
    · exact absurd hk (Nat.not_lt_zero k)
    · exact absurd hk (Nat.not_lt_zero k)
    · exact absurd hk (Nat.not_lt_zero k)
  · intro n k hk
    unfold L10 at hk
    dsimp only at hk
    split at hk
    · exact safe11_16 k (by omega)
    · exact safe11_17 k (by omega)
    · exact safe11_18 k (by omega)
    · exact safe11_19 k (by omega)
    · exact safe11_20 k (by omega)
    · exact safe11_21 k (by omega)
    · exact safe11_22 k (by omega)
    · exact absurd hk (Nat.not_lt_zero k)

#print axioms full11
end ContactProofs.Search
