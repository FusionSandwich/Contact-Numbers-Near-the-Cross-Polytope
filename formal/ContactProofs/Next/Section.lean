/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Next.Setup
import ContactProofs.PaperA.CriticalSizes
import ContactProofs.Next.Prereq.Survivors
import ContactProofs.Next.Prereq.ExactMisses

/-! # Eleven §2, a seven-point sphere at cost thirteen -/

open Classical Finset
noncomputable section
namespace ContactProofs.Next
open PaperA

variable {S Z : Points} {x a p b q : E 4}

/-- All the slack is spent on the fourth internal edge. -/
structure SectionData (S Z : Points) : Prop where
  sub : Z ⊆ S
  sep : Separated S
  size : Z.card = 7
  edges : noncontacts Z = 4
  cost : ∀ x ∈ S \ Z, misses Z x = 3
  clique : AllTouch (S \ Z)
  outs : (S \ Z).card = 3
  center : ∃ c, OnSphere Z c ∧ (criticalParts (N Z)).card = 3 ∧
    ∀ x ∈ S \ Z, dist x c ^ 2 ≠ 1/2

namespace SectionData

theorem inside (h : SectionData S Z) : Separated Z := Values.sep_sub h.sep h.sub

/-- One vertex missed by x and one neighbour in its critical component. -/
structure Arm (Z : Points) (x a p : E 4) : Prop where
  miss : a ∈ Z
  hit : p ∈ Z
  far : 1 < dist x a
  near : dist x p = 1
  edge : 1 < dist a p

theorem arm (h : SectionData S Z) (hx : x ∈ S \ Z)
    (ha : a ∈ Z) (hm : dist x a ≠ 1) : ∃ p, Arm Z x a p := by
  obtain ⟨c,hc,hn,ho⟩ := h.center
  have he := exact_misses hc h.inside (ho x hx) ((h.cost x hx).trans hn.symm)
  let i : Z := ⟨a,ha⟩
  let C := piece (N Z) i
  have hC : C ∈ criticalParts (N Z) := he.1 i hm
  have hi : i ∈ C := self_mem_piece _ _
  have hl := component_linked (mem_filter.mp hC).1
  have hsize : 2 ≤ (partPoints C).card := by rw [card_partPoints]; exact hc.two_le hC
  obtain ⟨p,hp⟩ := hl.has_neighbor hsize ((mem_partPoints i).mpr hi)
  obtain ⟨hp',hd⟩ := neighbor_mem.mp hp
  have hpz := partPoints_subset C hp'
  let j : Z := ⟨p,hpz⟩
  have hj : j ∈ C := (mem_partPoints j).mp hp'
  have hne : x ≠ a := fun h' => (mem_sdiff.mp hx).2 (h' ▸ ha)
  refine ⟨p,ha,hpz,lt_of_le_of_ne (h.sep (mem_sdiff.mp hx).1 (h.sub ha) hne) (Ne.symm hm),?_,hd⟩
  by_contra hn'
  have heq : i = j := (he.2 C hC).unique ⟨hi,hm⟩ ⟨hj,hn'⟩
  have he' : a = p := congrArg (fun z : Z => z.val) heq
  change 1 < dist a p at hd
  rw [he',dist_self] at hd
  norm_num at hd

/-- The two pairs are anticomplete in the noncontact graph. -/
def Apart (a p b q : E 4) : Prop :=
  dist a b = 1 ∧ dist a q = 1 ∧ dist p b = 1 ∧ dist p q = 1

theorem Apart.symm (h : Apart a p b q) : Apart b q a p := by
  unfold Apart
  rw [dist_comm b a,dist_comm b p,dist_comm q a,dist_comm q p]
  exact ⟨h.1,h.2.2.1,h.2.1,h.2.2.2⟩

set_option maxHeartbeats 600000 in
private theorem apart_from_component {C : Finset Z} {i j k l : Z}
    (hs : Separated Z) (hC : C ∈ components (N Z)) (hi : i ∈ C) (hj : j ∉ C)
    (hik : 1 < dist i.val k.val) (hjl : 1 < dist j.val l.val) :
    Apart i.val k.val j.val l.val := by
  have hk : k ∈ C := (edge_mem_iff hC ((N_pos_iff Z i k).mpr hik)).mp hi
  have hl : l ∉ C := fun hm => hj ((edge_mem_iff hC ((N_pos_iff Z j l).mpr hjl)).mpr hm)
  exact ⟨between_parts hs hC hi hj, between_parts hs hC hi hl,
    between_parts hs hC hk hj, between_parts hs hC hk hl⟩

set_option maxHeartbeats 800000 in
theorem apart (h : SectionData S Z) (hx : x ∈ S \ Z)
    (ha : Arm Z x a p) (hb : Arm Z x b q) (hne : a ≠ b) : Apart a p b q := by
  obtain ⟨c,hc,hn,ho⟩ := h.center
  have he := exact_misses hc h.inside (ho x hx) ((h.cost x hx).trans hn.symm)
  let i : Z := ⟨a,ha.miss⟩
  let j : Z := ⟨b,hb.miss⟩
  let k : Z := ⟨p,ha.hit⟩
  let l : Z := ⟨q,hb.hit⟩
  let C := piece (N Z) i
  have hfar : dist x i.val ≠ 1 := ha.far.ne'
  have hfar' : dist x j.val ≠ 1 := hb.far.ne'
  have hc' : C ∈ criticalParts (N Z) := he.1 i hfar
  have hC : C ∈ components (N Z) := (mem_filter.mp hc').1
  have hi : i ∈ C := self_mem_piece _ _
  have hne' : i ≠ j := fun e => hne (congrArg (fun z : Z => z.val) e)
  have hj : j ∉ C := fun hm => hne' ((he.2 C hc').unique ⟨hi,hfar⟩ ⟨hm,hfar'⟩)
  exact apart_from_component (i := i) (j := j) (k := k) (l := l)
    h.inside hC hi hj ha.edge hb.edge

theorem three_arms (h : SectionData S Z) (hx : x ∈ S \ Z) :
    ∃ a p b q d r, Arm Z x a p ∧ Arm Z x b q ∧ Arm Z x d r ∧
      Apart a p b q ∧ Apart a p d r ∧ Apart b q d r := by
  let M := Z.filter fun y => dist x y ≠ 1
  have hm : M.card = 3 := h.cost _ hx
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < M.card by omega)
  obtain ⟨b,d,hbd,he⟩ := card_eq_two.mp
    (show (M.erase a).card = 2 by rw [card_erase_of_mem ha,hm])
  have hb : b ∈ M.erase a := by rw [he]; simp
  have hd : d ∈ M.erase a := by rw [he]; simp
  obtain ⟨hba,hb⟩ := mem_erase.mp hb
  obtain ⟨hda,hd⟩ := mem_erase.mp hd
  obtain ⟨p,hp⟩ := h.arm hx (mem_filter.mp ha).1 (mem_filter.mp ha).2
  obtain ⟨q,hq⟩ := h.arm hx (mem_filter.mp hb).1 (mem_filter.mp hb).2
  obtain ⟨r,hr⟩ := h.arm hx (mem_filter.mp hd).1 (mem_filter.mp hd).2
  exact ⟨a,p,b,q,d,r,hp,hq,hr,h.apart hx hp hq (Ne.symm hba),
    h.apart hx hp hr (Ne.symm hda),h.apart hx hq hr hbd⟩

end SectionData

#print axioms SectionData.three_arms
end ContactProofs.Next
