/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Next.Heavy
import ContactProofs.Next.Prereq.Deletion
import ContactProofs.Next.Prereq.IndependentSide
import ContactProofs.Next.Prereq.Locus

/-! # Eleven §3, size and cost of the heavy component on eight and nine vertices -/

open Classical Finset
noncomputable section
namespace ContactProofs.Next
open PaperA

variable {S U : Points}

theorem six_in_eight (hs : Separated S) (hn : 8 ≤ S.card) (hu : HeavyPart S U) :
    6 ≤ U.card := by
  have hl := five_in_eight hs hn hu
  by_contra! h
  have hw : S \ U ⊆ S := sdiff_subset
  have hi := hu.independent hs hw (x := 0) (fun _ hz hm => ((mem_sdiff.mp hz).2 hm).elim)
  have hwc := card_sdiff_of_subset hu.subset
  have hb := common_plane (by decide) (Values.sep_sub hs hw) hi (by omega)
    (Values.sep_sub hs hu.subset) (fun _ hx _ hy => hu.touches hs hx hy)
  omega

/-- The last cycle of Paper A costs an edge in addition to a spanning tree. -/
theorem six_edges (hs : Separated S) (hn : S.card = 8) (hp : Persists S) :
    6 ≤ noncontacts S := by
  obtain ⟨U,D,h⟩ := (hp.robust (by omega)).data hs
  have hu := six_in_eight hs hn.ge h.root
  have hc := h.last_cycle (by omega)
  have hg := cycle_mono h.root.linked h.family.subset h.family.nonempty
  have hm := noncontacts_mono h.root.subset
  omega

/-- The sparse nine-point counterexample would consist of seven heavy
vertices and two isolated anchors. No prism calculation is used. -/
theorem nine_core (hs : Separated S) (hn : S.card = 9) (hp : Persists S)
    (hk : noncontacts S ≤ 9) :
    ∃ U, HeavyPart S U ∧ U.card = 7 ∧ noncontacts U = 9 ∧ noncontacts S = 9 ∧
      ∀ x ∈ S, (neighbors S x).card ≤ 3 := by
  obtain ⟨U,D,h⟩ := (hp.robust (by omega)).data hs
  obtain ⟨a,ha⟩ := h.root.linked.1
  have hsa := h.root.subset ha
  have hsize : (S.erase a).card = 8 := by rw [card_erase_of_mem hsa,hn]
  have hsub : D a ⊆ U.erase a :=
    fun _ hx => mem_erase.mpr ⟨(mem_erase.mp ((h.after a hsa).subset hx)).1,
      h.family.inside a hsa hx⟩
  have hu := (six_in_eight (h.erase_sep a) hsize.ge (h.after a hsa)).trans (card_le_card hsub)
  rw [card_erase_of_mem ha] at hu
  have hc := cycle_chain 1 h hp (by omega)
  have hg := cycle_mono h.root.linked h.family.subset h.family.nonempty
  have hm := noncontacts_mono h.root.subset
  refine ⟨U,h.root,by omega,by omega,by omega,?_⟩
  intro x hx
  have he := six_edges (h.erase_sep x) (by rw [card_erase_of_mem hx,hn])
    (hp.subset (erase_subset x S))
  have := erase_cost hs hx
  omega

#print axioms six_in_eight
#print axioms nine_core

end ContactProofs.Next
