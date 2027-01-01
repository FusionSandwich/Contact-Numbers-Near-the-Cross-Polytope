/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.DepthStep
import ContactProofs.PaperA.Budget

/-! # Strict increase of cycle rank in a block -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {Z S U : Finset (E d)} {C : Finset Z}
variable {D : E d → Finset (E d)} {c x : E d}

/-- A proper induced subset containing at least two vertices cannot
have the same cycle rank as a block without cut vertices. -/
theorem Deletions.strict_growth (h : Deletions S U D) {T : Finset (E d)}
    (ht : T ⊆ central S D) (hn : 2 ≤ T.card) (hne : ¬ central S D ⊆ T) :
    noncontacts T + (central S D).card < noncontacts (central S D) + T.card := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨x,hx,hxt,y,hy,hyt,he⟩ :=
    h.family.central_linked.2 T ⟨a,ht ha,ha⟩ hne
  have hs : T.erase y ⊆ (central S D).erase y := by
    intro z hz
    obtain ⟨hz',hz''⟩ := mem_erase.mp hz
    exact mem_erase.mpr ⟨hz',ht hz''⟩
  have hpos : (T.erase y).Nonempty :=
    card_pos.mp (by rw [card_erase_of_mem hyt]; omega)
  have hg := (h.family.erase_linked hy).cycle_mono hs hpos
  rw [card_erase_of_mem hyt,card_erase_of_mem hy] at hg
  have hsub : insert x (neighbors T y) ⊆ neighbors (central S D) y := by
    intro z hz
    rcases mem_insert.mp hz with hh|hh
    · rw [hh]
      exact neighbor_mem.mpr ⟨hx,by rwa [dist_comm]⟩
    · exact neighbor_mem.mpr ⟨ht (neighbor_mem.mp hh).1,(neighbor_mem.mp hh).2⟩
  have hd := card_le_card hsub
  rw [card_insert_of_notMem (show x ∉ neighbors T y from fun h => hxt (neighbor_mem.mp h).1)] at hd
  have hsize := card_le_card ht
  rw [erase_cost (separated_subset h.central_sep ht) hyt,erase_cost h.central_sep hy]
  omega

#print axioms Deletions.strict_growth

end ContactProofs.PaperA
