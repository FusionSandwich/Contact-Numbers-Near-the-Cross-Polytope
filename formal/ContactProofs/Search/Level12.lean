/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Level11
import ContactProofs.Search.Data.C12_21_0
import ContactProofs.Search.Data.C12_22_0
import ContactProofs.Search.Data.C12_23_0
import ContactProofs.Search.Data.C12_24_0
import ContactProofs.Search.Data.C12_25_0
import ContactProofs.Search.Data.T12

/-! # All graphs at level 12 -/

namespace ContactProofs.Search

noncomputable def L12 : Lists where
  N := fun n => match n with
    | 26 => 1
    | _ => 0
  T := fun n => match n with
    | 26 => T12_26
    | _ => .leaf 0

theorem safe12_25 : ∀ k < 1, Safe 12 53 L12.has 25 (T11_25.get k) := by
  have l0 : D12_25_0.length = 1 := by decide +kernel
  have c0 := runNodes_sound (L := L12.has) (by norm_num) (by norm_num) (fun _ h => h)
    (fun k h => absurd h (Nat.not_lt_zero k)) D12_25_0 0 C12_25_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem safe12_24 : ∀ k < 1, Safe 12 53 L12.has 24 (T11_24.get k) := by
  have l0 : D12_24_0.length = 1 := by decide +kernel
  have c0 := runNodes_sound (L := L12.has) (by norm_num) (by norm_num) (fun _ h => by obtain ⟨k,hk,_⟩ := h; exact absurd hk (Nat.not_lt_zero k))
    (safe12_25) D12_24_0 0 C12_24_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem safe12_23 : ∀ k < 1, Safe 12 53 L12.has 23 (T11_23.get k) := by
  have l0 : D12_23_0.length = 1 := by decide +kernel
  have c0 := runNodes_sound (L := L12.has) (by norm_num) (by norm_num) (fun _ h => by obtain ⟨k,hk,_⟩ := h; exact absurd hk (Nat.not_lt_zero k))
    (safe12_24) D12_23_0 0 C12_23_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem safe12_22 : ∀ k < 1, Safe 12 53 L12.has 22 (T11_22.get k) := by
  have l0 : D12_22_0.length = 1 := by decide +kernel
  have c0 := runNodes_sound (L := L12.has) (by norm_num) (by norm_num) (fun _ h => by obtain ⟨k,hk,_⟩ := h; exact absurd hk (Nat.not_lt_zero k))
    (safe12_23) D12_22_0 0 C12_22_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem safe12_21 : ∀ k < 1, Safe 12 53 L12.has 21 (T11_21.get k) := by
  have l0 : D12_21_0.length = 1 := by decide +kernel
  have c0 := runNodes_sound (L := L12.has) (by norm_num) (by norm_num) (fun _ h => by obtain ⟨k,hk,_⟩ := h; exact absurd hk (Nat.not_lt_zero k))
    (safe12_22) D12_21_0 0 C12_21_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem many12_26 : many 26 106 1 T12_26 = true := by decide +kernel

theorem full12 : Full 12 53 L12.has := by
  refine full_next (by norm_num) (by norm_num) full11 ?_ ?_
  · intro n g hg
    have hg0 := hg
    obtain ⟨k,hk,_⟩ := hg0
    change k < L12.N n at hk
    unfold L12 at hk
    dsimp only at hk
    split at hk
    · exact many_sound (by norm_num) many12_26 hg
    · exact absurd hk (Nat.not_lt_zero k)
  · intro n k hk
    unfold L11 at hk
    dsimp only at hk
    split at hk
    · exact safe12_21 k (by omega)
    · exact safe12_22 k (by omega)
    · exact safe12_23 k (by omega)
    · exact safe12_24 k (by omega)
    · exact safe12_25 k (by omega)
    · exact absurd hk (Nat.not_lt_zero k)

#print axioms full12
end ContactProofs.Search
