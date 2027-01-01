/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Next.Arms
import ContactProofs.Next.SectionBudget
import ContactProofs.Next.Marks
import ContactProofs.Next.Chords
import ContactProofs.Next.Tree

/-! # Eleven §2, a marked leaf on the seven-point sphere

If an unmarked outsider misses one end of a pair, and the other two
chosen contacts serve as anchors, the four-site equality test forces
the missed end to be marked. Only a leaf of the three-vertex path can
have this property. -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.Next
open PaperA SectionData

variable {X S Z : Points} {a b p q r t x y d : E 4}

theorem SectionData.short (h : SectionData S Z) (hx : x ∈ Z) (hy : y ∈ Z)
    (hne : x ≠ y) : Short x y := by
  obtain ⟨c,hc,_⟩ := h.center
  apply short_of_bound h.inside hx hy hne
  have ha := hc x hx
  have hb := hc y hy
  rw [dist_eq_norm] at ha hb
  have he := sq_nonneg ‖(x-c) + (y-c)‖
  rw [norm_add_sq_real] at he
  unfold sqd
  rw [dist_eq_norm,← sub_sub_sub_cancel_right x y c,norm_sub_sq_real]
  linarith

theorem unit_short (h : dist x y = 1) : Short x y := by
  unfold Short
  rw [sqd_unit h]
  norm_num

theorem unit_ne (h : dist x y = 1) : x ≠ y := ne_of_unit (sqd_unit h)

/-- The four sites x,a,p,t have two touching anchors q,r.
If xa were short, x and a would be opposite to t in the sign
partition, and then x and p would have to miss each other. -/
theorem mark_end (bad : Bad X) (hs : S ⊆ X) (h : SectionData S Z)
    (hx : x ∈ S \ Z) (mx : ¬ Mark X x)
    (arm : Arm Z x a p) (ht : t ∈ Z) (hpt : p ≠ t)
    (hxt : dist x t = 1) (hat : dist a t = 1)
    (hqr : dist q r = 1) (xq : dist x q = 1) (xr : dist x r = 1)
    (aq : dist a q = 1) (ar : dist a r = 1) (pq : dist p q = 1) (pr : dist p r = 1)
    (tq : dist t q = 1) (tr : dist t r = 1) : Mark X a := by
  by_contra ma
  have ha : x ≠ a := fun e => (mem_sdiff.mp hx).2 (e ▸ arm.miss)
  have sap : a ≠ p := by
    intro he
    have := arm.edge
    norm_num [he] at this
  have xa := bad.short (hs (mem_sdiff.mp hx).1) (hs (h.sub arm.miss)) ha mx ma
  have ap := h.short arm.miss arm.hit sap
  have pt := h.short arm.hit ht hpt
  have tp : Short t p := by unfold Short; rw [sqd_comm]; exact pt
  have pa : Short p a := by unfold Short; rw [sqd_comm]; exact ap
  have l1 : Link q r x a t p :=
    ⟨sqd_unit hqr,sqd_unit xq,sqd_unit xr,sqd_unit aq,sqd_unit ar,sqd_unit tq,
      sqd_unit tr,sqd_unit pq,sqd_unit pr,xa,unit_short hxt,unit_short arm.near,
      unit_short hat,ap,tp⟩
  have h2 := l1.rigid.2.1 (sqd_unit hxt) (sqd_unit hat)
  have l2 : Link q r x p a t :=
    ⟨sqd_unit hqr,sqd_unit xq,sqd_unit xr,sqd_unit pq,sqd_unit pr,sqd_unit aq,
      sqd_unit ar,sqd_unit tq,sqd_unit tr,unit_short arm.near,xa,unit_short hxt,
      pa,pt,unit_short hat⟩
  have hp : sqd p a ≠ 1 := by rw [sqd_comm]; exact (square_long arm.edge).ne'
  have hh := l2.rigid.2.2 (by rw [h2]; norm_num) hp
  linarith [sqd_unit arm.near]

/-- A leaf whose unique neighbour is not itself a leaf. -/
structure MarkedLeaf (X Z : Points) (a : E 4) : Prop where
  mem : a ∈ Z
  marked : Mark X a
  leaf : ∃ p ∈ Z, (∀ z ∈ Z, 1 < dist a z → z = p) ∧
    ∃ t ∈ Z, t ≠ a ∧ 1 < dist p t

theorem MarkedLeaf.only (ha : MarkedLeaf X Z a) (hb : MarkedLeaf X Z b)
    (bad : Bad X) (h9 : NineBound X) (hz : Z ⊆ X) : a = b := by
  by_contra hne
  have hd := bad.clique h9 (hz ha.mem) (hz hb.mem) hne ha.marked hb.marked
  obtain ⟨p,_,hp,t,ht,htn,he⟩ := ha.leaf
  obtain ⟨q,_,hq,_⟩ := hb.leaf
  have hbp := hp b hb.mem hd
  subst p
  exact htn ((hq t ht he).trans (hq a ha.mem (by rwa [dist_comm])).symm)

set_option maxHeartbeats 600000 in
theorem unmarked_leaf (bad : Bad X) (h9 : NineBound X) (hs : S ⊆ X) (h : SectionData S Z)
    (hx : x ∈ S \ Z) (mx : ¬ Mark X x) :
    ∃ a, MarkedLeaf X Z a ∧ 1 < dist x a := by
  obtain ⟨a,p,b,q,d,r,t,L⟩ := h.layout hx
  have htp : dist t p ≠ 1 := by
    intro tp
    have mb := mark_end bad hs h hx mx L.two L.inside (unit_ne L.tb.2).symm
      L.hit (by rw [dist_comm]; exact L.tb.1) L.ad.2.2.2 L.one.near L.three.near
      L.ab.symm.2.1 L.bd.2.1 L.ab.symm.2.2.2 L.bd.2.2.2 tp L.td.2
    have md := mark_end bad hs h hx mx L.three L.inside (unit_ne L.td.2).symm
      L.hit (by rw [dist_comm]; exact L.td.1) L.ab.2.2.2 L.one.near L.two.near
      L.ad.symm.2.1 L.bd.symm.2.1 L.ad.symm.2.2.2 L.bd.symm.2.2.2 tp L.tb.2
    exact (bad.clique h9 (hs (h.sub L.two.miss)) (hs (h.sub L.three.miss))
      (unit_ne L.bd.1) mb md).ne' L.bd.1
  have hta := L.single htp
  have ma := mark_end bad hs h hx mx L.one L.inside L.distinct.symm
    L.hit (by rwa [dist_comm]) L.bd.2.2.2 L.two.near L.three.near
    L.ab.2.1 L.ad.2.1 L.ab.2.2.2 L.ad.2.2.2 L.tb.2 L.td.2
  have hpt : 1 < dist p t := by
    rw [dist_comm]
    exact lt_of_le_of_ne (h.inside L.inside L.one.hit L.distinct) (Ne.symm htp)
  refine ⟨a,⟨L.one.miss,ma,p,L.one.hit,?_,t,L.inside,L.different,hpt⟩,L.one.far⟩
  intro z hz he
  rcases L.cover z hz with e | e | e | e | e | e | e
  · norm_num [e] at he
  · exact e
  · exact (he.ne' (e.symm ▸ L.ab.1)).elim
  · exact (he.ne' (e.symm ▸ L.ab.2.1)).elim
  · exact (he.ne' (e.symm ▸ L.ad.1)).elim
  · exact (he.ne' (e.symm ▸ L.ad.2.1)).elim
  · rw [e,dist_comm,hta] at he
    exact (lt_irrefl _ he).elim

/-- Eleven §2, the four-edge case. The common marked leaf has its
internal neighbour and all three outsiders as noncontact neighbours. -/
theorem section_impossible (bad : Bad X) (h9 : NineBound X) (hs : S ⊆ X) (hn : S.card = 10)
    (hk : noncontacts S = 13) (h : SectionData S Z) : False := by
  have hz := h.sub.trans hs
  have hex : ∃ x ∈ S \ Z, ¬ Mark X x := by
    by_contra! hm
    obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp (show 1 < (S \ Z).card by rw [h.outs]; decide)
    exact (bad.clique h9 (hs (mem_sdiff.mp hx).1) (hs (mem_sdiff.mp hy).1) hne
      (hm x hx) (hm y hy)).ne' (h.clique x hx y hy hne)
  obtain ⟨x,hx,mx⟩ := hex
  obtain ⟨a,ha,he⟩ := unmarked_leaf bad h9 hs h hx mx
  have hm : S \ Z ⊆ neighbors S a := by
    intro y hy
    obtain ⟨hyS,hyZ⟩ := mem_sdiff.mp hy
    refine neighbor_mem.mpr ⟨hyS,?_⟩
    by_cases my : Mark X y
    · exact bad.clique h9 (hz ha.mem) (hs hyS) (fun e => hyZ (e ▸ ha.mem)) ha.marked my
    obtain ⟨b,hb,hh⟩ := unmarked_leaf bad h9 hs h hy my
    rw [dist_comm,ha.only hb bad h9 hz]
    exact hh
  obtain ⟨p,hp⟩ := h.arm hx ha.mem he.ne'
  have hsub : insert p (S \ Z) ⊆ neighbors S a :=
    insert_subset (neighbor_mem.mpr ⟨h.sub hp.hit,hp.edge⟩) hm
  have ht := (card_le_card hsub).trans (bad.degree_ten h9 hs hn hk (h.sub ha.mem))
  rw [card_insert_of_notMem (fun he => (mem_sdiff.mp he).2 hp.hit),h.outs] at ht
  omega

theorem Bad.no_seven (bad : Bad X) (h9 : NineBound X) : NoSeven X := by
  intro S hs hn hk c
  by_contra! h
  exact section_impossible bad h9 hs hn hk (bad.section_data hs hn hk c h)

#print axioms Bad.no_seven
end ContactProofs.Next
