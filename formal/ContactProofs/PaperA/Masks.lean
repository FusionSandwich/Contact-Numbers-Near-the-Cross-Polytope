/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Statements

/-! # Disjoint sets of positions for minus signs -/

open Finset
namespace ContactProofs.PaperA

variable {ι : Type*} [DecidableEq ι]

theorem two_masks (s : Finset ι) (k : ℕ) (h : 2 * k ≤ s.card) :
    ∃ a b : Finset ι, a ⊆ s ∧ b ⊆ s ∧ a.card = k ∧ b.card = k ∧ Disjoint a b := by
  obtain ⟨a, ha, hca⟩ := exists_subset_card_eq (s := s) (n := k) (by omega)
  obtain ⟨b, hb, hcb⟩ := exists_subset_card_eq (s := s \ a) (n := k) (by
    rw [card_sdiff_of_subset ha]; omega)
  exact ⟨a, b, ha, hb.trans sdiff_subset, hca, hcb, (Disjoint.mono_left hb sdiff_disjoint).symm⟩

theorem three_masks (s : Finset ι) (k : ℕ) (h : 3 * k ≤ s.card) :
    ∃ a b c : Finset ι, a.card = k ∧ b.card = k ∧ c.card = k ∧
      Disjoint a b ∧ Disjoint a c ∧ Disjoint b c := by
  obtain ⟨a, ha, hca⟩ := exists_subset_card_eq (s := s) (n := k) (by omega)
  obtain ⟨b, c, hb, hc, hcb, hcc, hbc⟩ := two_masks (s \ a) k (by
    rw [card_sdiff_of_subset ha]; omega)
  exact ⟨a, b, c, hca, hcb, hcc, (Disjoint.mono_left hb sdiff_disjoint).symm,
    (Disjoint.mono_left hc sdiff_disjoint).symm, hbc⟩

end ContactProofs.PaperA
