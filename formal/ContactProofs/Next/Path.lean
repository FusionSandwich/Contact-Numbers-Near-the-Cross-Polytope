/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Next.Heavy
import ContactProofs.Next.Count
import ContactProofs.Next.MissCounts
import ContactProofs.Next.Chords
import ContactProofs.Next.Prereq.Growth

/-! # Eleven §3, the path with three anchors -/

open Classical Finset
noncomputable section
namespace ContactProofs.Next
open PaperA

variable {X S U T W P Q : Points} {a b r u v w t x y : E 4}

theorem heavy_four (hs : Separated T) (hn : T.card = 7) (he : noncontacts T ≤ 3)
    (hw : HeavyPart T W) : W.card = 4 ∧ noncontacts W = 3 := by
  have hh := four_in_part hs hw (Subset.refl T) hn.ge
  have hi : T ∩ W ⊆ W := inter_subset_right
  have ht := hh.trans (card_le_card hi)
  have := tree_bound hw.linked
  have hm := noncontacts_mono hw.subset
  omega

/-- A linked pair with a specified end. -/
theorem pair_mate (hp : Linked P) (hn : P.card = 2) (hx : x ∈ P) :
    ∃ y ∈ P, 1 < dist x y ∧ P = {x,y} := by
  obtain ⟨y,hy⟩ := hp.has_neighbor hn.ge hx
  obtain ⟨hm,hd⟩ := neighbor_mem.mp hy
  have hne : x ≠ y := by rintro rfl; norm_num at hd
  exact ⟨y,hm,hd,(eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hm))
    (by simp [hne,hn])).symm⟩

private theorem cross_contacts (hk : noncontacts W = 3)
    (he : W = {u,w,v,t}) (huw : 1 < dist u w) (hvt : 1 < dist v t)
    (hut : 1 < dist u t) (huv : u ≠ v) (hwv : w ≠ v) (hwt : w ≠ t) :
    dist u v = 1 ∧ dist v w = 1 ∧ dist w t = 1 := by
  have nuw : u ≠ w := by rintro rfl; norm_num at huw
  have nvt : v ≠ t := by rintro rfl; norm_num at hvt
  have nut : u ≠ t := by rintro rfl; norm_num at hut
  subst W
  have hu : u ∉ ({w,v,t} : Points) := by simp [nuw,huv,nut]
  have hw : w ∉ ({v,t} : Points) := by simp [hwv,hwt]
  have hv : v ∉ ({t} : Points) := by simp [nvt]
  rw [noncontacts_insert hu, noncontacts_insert hw, noncontacts_insert hv] at hk
  have h0 : noncontacts {t} = 0 := by simp [noncontacts, Values.edge_one]
  rw [h0] at hk
  rw [misses_insert u hw, misses_insert u hv, misses_insert w hv,
    misses_singleton v t, misses_singleton u t, misses_singleton w t,
    if_neg hvt.ne', if_neg huw.ne', if_neg hut.ne'] at hk
  rw [dist_comm v w]
  split_ifs at hk <;> first | omega | exact ⟨by assumption,by assumption,by assumption⟩

/-- Four vertices of the heavy part have a spanning matching from the
signs. The one remaining edge joins the pairs, giving a path. -/
theorem path_order (hs : Separated T) (hn : T.card = 7) (he : noncontacts T ≤ 3)
    (hw : HeavyPart T W) :
    ∃ u v w t, W = {u,w,v,t} ∧ sqd u v = 1 ∧ sqd v w = 1 ∧ sqd w t = 1 ∧
      u ≠ w ∧ v ≠ t ∧ u ≠ t := by
  obtain ⟨hwc,hwk⟩ := heavy_four hs hn he hw
  obtain ⟨P,Q,h⟩ := heavy_option hs hn.ge hw
  have sub := union_subset h.left h.right
  have hc := card_le_card sub
  rw [card_union_of_disjoint h.disj] at hc
  have := h.sizeLeft
  have := h.sizeRight
  have hp : P.card = 2 := by omega
  have hq : Q.card = 2 := by omega
  have hall : P ∪ Q = W :=
    eq_of_subset_of_card_le sub (by rw [card_union_of_disjoint h.disj]; omega)
  obtain ⟨a,ha⟩ := h.connectedLeft.1
  obtain ⟨b,hb⟩ := h.connectedRight.1
  have hnot : ¬ W ⊆ P := fun hh => disjoint_left.mp h.disj (hh (h.right hb)) hb
  obtain ⟨t,ht,htp,u,_,hu,htu⟩ := hw.linked.2 P ⟨a,h.left ha,ha⟩ hnot
  have htq : t ∈ Q := (mem_union.mp (hall.symm ▸ ht : t ∈ P ∪ Q)).resolve_left htp
  obtain ⟨w,hw',huw,ep⟩ := pair_mate h.connectedLeft hp hu
  obtain ⟨v,hv,htv,eq⟩ := pair_mate h.connectedRight hq htq
  have hut : 1 < dist u t := by rwa [dist_comm]
  have hvt : 1 < dist v t := by rwa [dist_comm]
  have hset : W = {u,w,v,t} := by
    rw [← hall,ep,eq]
    ext z
    simp only [mem_union,mem_insert,mem_singleton]
    tauto
  have nd (i j : E 4) (hi : i ∈ P) (hj : j ∈ Q) : i ≠ j :=
    fun h' => disjoint_left.mp h.disj hi (h'.symm ▸ hj)
  obtain ⟨huv,hvw,hwt⟩ := cross_contacts hwk hset
    huw hvt hut (nd _ _ hu hv) (nd _ _ hw' hv) (nd _ _ hw' htq)
  exact ⟨u,v,w,t,hset,sqd_unit huv,sqd_unit hvw,sqd_unit hwt,
    by rintro rfl; norm_num at huw,by rintro rfl; norm_num at hvt,nd _ _ hu htq⟩

private theorem two_of_four {α : Type*} (P : α → Prop) {u w v t p q : α}
    (hp : p = u ∨ p = w ∨ p = v ∨ p = t)
    (hq : q = u ∨ q = w ∨ q = v ∨ q = t)
    (hne : p ≠ q) (ep : P p) (eq : P q) :
    (P u ∧ P v) ∨ (P v ∧ P w) ∨ (P w ∧ P t) ∨
    (P u ∧ P t) ∨ (P u ∧ P w) ∨ (P v ∧ P t) := by
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
  · exact (hne rfl).elim
  · exact .inr (.inr (.inr (.inr (.inl ⟨ep,eq⟩))))
  · exact .inl ⟨ep,eq⟩
  · exact .inr (.inr (.inr (.inl ⟨ep,eq⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨eq,ep⟩))))
  · exact (hne rfl).elim
  · exact .inr (.inl ⟨eq,ep⟩)
  · exact .inr (.inr (.inl ⟨ep,eq⟩))
  · exact .inl ⟨eq,ep⟩
  · exact .inr (.inl ⟨ep,eq⟩)
  · exact (hne rfl).elim
  · exact .inr (.inr (.inr (.inr (.inr (⟨ep,eq⟩)))))
  · exact .inr (.inr (.inr (.inl ⟨eq,ep⟩)))
  · exact .inr (.inr (.inl ⟨eq,ep⟩))
  · exact .inr (.inr (.inr (.inr (.inr (⟨eq,ep⟩)))))
  · exact (hne rfl).elim

set_option maxHeartbeats 600000 in
/-- Missing an anchor leaves at least two contacts on the four-path. -/
theorem gets_chord (hs : Separated S) (hx : x ∈ S) (hd : (neighbors S x).card ≤ 3)
    (hw : W ⊆ S) (hn : x ∉ W) (hc : W.card = 4) (he : W = {u,w,v,t})
    (hr : r ∈ S) (hr' : r ∉ W) (hm : 1 < dist x r) : Chord u v w t x := by
  have hsub : insert r (neighbors W x) ⊆ neighbors S x :=
    insert_subset (neighbor_mem.mpr ⟨hr,hm⟩) (neighbors_mono hw _)
  have hb := (card_le_card hsub).trans hd
  rw [card_insert_of_notMem (fun h => hr' (neighbor_mem.mp h).1)] at hb
  have hm' : W.filter (fun y => dist x y ≠ 1) = neighbors W x := by
    ext y
    simp only [mem_filter,neighbor_mem]
    exact ⟨fun h => ⟨h.1,lt_of_le_of_ne (hs hx (hw h.1) (fun e => hn (e ▸ h.1)))
      (Ne.symm h.2)⟩, fun h => ⟨h.1,h.2.ne'⟩⟩
  have hh := degree_add_misses W x
  rw [misses,hm'] at hh
  have hdw : 1 < degree W x := by omega
  unfold degree at hdw
  obtain ⟨p,hp,q,hq,hne⟩ := one_lt_card.mp hdw
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  obtain ⟨hq,hq'⟩ := mem_filter.mp hq
  have ep := sqd_unit hp'
  have eq := sqd_unit hq'
  rw [he] at hp hq
  simp only [mem_insert,mem_singleton] at hp hq
  exact two_of_four (fun a => sqd x a = 1) hp hq hne ep eq

#print axioms path_order
#print axioms gets_chord
end ContactProofs.Next
