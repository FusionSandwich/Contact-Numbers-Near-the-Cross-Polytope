/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.SixDrops

/-! # A twelve-point subset with full noncontact degrees at most four -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {X U B : Finset (E 6)}

/-- If B omits one vertex of U, it is a leaf. Remove its neighbour.
All remaining degree bounds are in X, including the edges to the removed vertex. -/
theorem twelve_low (h : HeavyPart X U) (hX : Separated X)
    (hn : U.card = 13) (he : noncontacts U = 25) (hb : B ⊆ U)
    (hb' : 12 ≤ B.card) (he' : noncontacts B = B.card+12)
    (hh : ∀ x ∈ B, (neighbors B x).card ≤ 4) :
    ∃ L ⊆ U, L.card = 12 ∧ ∀ x ∈ L, (neighbors X x).card ≤ 4 := by
  have sub (x) (hx : x ∈ U) : neighbors X x ⊆ U := by
    intro y hy
    exact h.closed hx (neighbor_mem.mp hy).1 (neighbor_mem.mp hy).2
  have low (x) (hx : x ∈ B) (hs : neighbors X x ⊆ B) : (neighbors X x).card ≤ 4 := by
    refine le_trans (card_le_card ?_) (hh x hx)
    intro y hy
    exact neighbor_mem.mpr ⟨hs hy,(neighbor_mem.mp hy).2⟩
  by_cases heq : B = U
  · subst B
    obtain ⟨z,hz⟩ := h.linked.1
    refine ⟨U.erase z,erase_subset _ _,by rw [card_erase_of_mem hz,hn],?_⟩
    exact fun x hx => low x (mem_of_mem_erase hx) (sub x (mem_of_mem_erase hx))
  have hl : B.card < U.card := lt_of_not_ge fun hc => heq (eq_of_subset_of_card_le hb hc)
  have hd : (U \ B).card = 1 := by rw [card_sdiff_of_subset hb]; omega
  obtain ⟨v,hv⟩ := card_eq_one.mp hd
  obtain ⟨hu,hv'⟩ := mem_sdiff.mp (show v ∈ U \ B by rw [hv]; simp)
  have hi : insert v B = U := eq_of_subset_of_card_le (insert_subset hu hb)
    (by rw [card_insert_of_notMem hv']; omega)
  have hm := noncontacts_insert hv'
  rw [hi] at hm
  have hc : (B.filter (fun z => dist v z ≠ 1)).card = 1 := by
    change misses B v = 1
    omega
  obtain ⟨z,hz⟩ := card_eq_one.mp hc
  have hzB : z ∈ B := (mem_filter.mp (show z ∈ B.filter (fun y => dist v y ≠ 1)
    by rw [hz]; simp)).1
  refine ⟨U.erase z,erase_subset _ _,by rw [card_erase_of_mem (hb hzB),hn],?_⟩
  intro x hx
  obtain ⟨hxz,hx⟩ := mem_erase.mp hx
  have hxx : x ∈ insert v B := hi.symm ▸ hx
  rcases mem_insert.mp hxx with hvx|hxb
  · subst v
    have hs : neighbors X x ⊆ B.filter (fun y => dist x y ≠ 1) := by
      intro y hy
      have ha : y ∈ insert x B := hi.symm ▸ sub x hx hy
      have hg := (neighbor_mem.mp hy).2
      have hne : y ≠ x := by intro he; rw [he,dist_self] at hg; norm_num at hg
      exact mem_filter.mpr ⟨(mem_insert.mp ha).resolve_left hne,hg.ne'⟩
    exact (card_le_card hs).trans (by omega)
  · apply low x hxb
    intro y hy
    have ha : y ∈ insert v B := hi.symm ▸ sub x hx hy
    apply (mem_insert.mp ha).resolve_left
    intro h'
    have ht : 1 < dist v x := by rw [dist_comm,← h']; exact (neighbor_mem.mp hy).2
    have hh : x ∈ B.filter (fun y => dist v y ≠ 1) := mem_filter.mpr ⟨hxb,ht.ne'⟩
    rw [hz] at hh
    exact hxz (mem_singleton.mp hh)

theorem FinalStage.six_subset (F : FinalStage X) (hw : F.w = 2)
    (he : noncontacts F.Q.B = F.Q.B.card+6) :
    ∃ L ⊆ F.A.U, L.card = 12 ∧ ∀ x ∈ L, (neighbors X x).card ≤ 4 := by
  obtain ⟨hn,hu,_,hb,hb',hh⟩ := F.six_graph hw he
  exact twelve_low F.root_heavy F.sep hn hu F.A.del.family.subset hb hb' hh

#print axioms twelve_low
#print axioms FinalStage.six_subset

end ContactProofs.PaperA
