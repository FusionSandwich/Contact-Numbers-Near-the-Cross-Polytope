/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Remainder
import ContactProofs.PaperA.Growth
import ContactProofs.PaperA.Survivors

/-! # The edge budget for two critical pairs and a critical triple -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {Z O : Finset (E d)} {c : E d}
variable {A B C : Finset Z} {i j : Z}

/-- Account for the two pair edges after any induced subconfiguration
disjoint from both pairs. -/
theorem two_pair_cost (ha : PairAxis A i) (hb : PairAxis B j) (hne : A ≠ B)
    {T : Finset (E d)} (ht : T ⊆ Z) (hta : Disjoint T (partPoints A))
    (htb : Disjoint T (partPoints B)) : noncontacts T + 2 ≤ noncontacts Z := by
  have hab := partPoints_disjoint (crit_disjoint ha.crit hb.crit hne)
  have hd : Disjoint (T ∪ partPoints A) (partPoints B) := by
    refine disjoint_left.mpr fun _ h h' => ?_
    exact (mem_union.mp h).elim (fun h => disjoint_left.mp htb h h')
      (fun h => disjoint_left.mp hab h h')
  have h₁ := (component_linked (mem_filter.mp ha.crit).1).contribution hta
  have h₂ := (component_linked (mem_filter.mp hb.crit).1).contribution hd
  rw [card_partPoints,ha.card] at h₁
  rw [card_partPoints,hb.card] at h₂
  have hu := noncontacts_mono (union_subset (union_subset ht (partPoints_subset A))
    (partPoints_subset B))
  omega

/-- Two edges are available for C, so its three vertices include two
points at distance one. The remaining vertices are mutually touching. -/
theorem path_edges (H : SectionData Z O c) (ha : PairAxis A i) (hb : PairAxis B j)
    (hc : C ∈ criticalParts (N Z)) (hab : A ≠ B) (hac : A ≠ C) (hbc : B ≠ C)
    (hn : C.card = 3) :
    (∃ p ∈ C, ∃ q ∈ C, p ≠ q ∧ dist p.val q.val = 1) ∧
    AllTouch (partPoints (remainderPoints A B C)) := by
  have hca := partPoints_disjoint (crit_disjoint ha.crit hc hac).symm
  have hcb := partPoints_disjoint (crit_disjoint hb.crit hc hbc).symm
  have he := H.edges
  constructor
  · have hcost := two_pair_cost ha hb hab (partPoints_subset C) hca hcb
    have hpos : 0 < contacts (partPoints C) := by
      unfold noncontacts at hcost he
      rw [card_partPoints,hn,show Nat.choose 3 2 = 3 by decide] at hcost
      omega
    unfold contacts at hpos
    obtain ⟨⟨x,y⟩,hxy⟩ := card_pos.mp (Nat.pos_of_ne_zero (by
      intro h
      rw [h] at hpos
      omega) : 0 < ((partPoints C).offDiag.filter (fun t => dist t.1 t.2 = 1)).card)
    obtain ⟨hm,hd⟩ := mem_filter.mp hxy
    obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hm
    change x ∈ partPoints C at hx
    change y ∈ partPoints C at hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    exact ⟨p,hp,q,hq,fun h => hne (congrArg (fun t : Z => t.val) h),hd⟩
  · let R := remainderPoints A B C
    have dis (D : Finset Z) (h : ∀ l ∈ R, l ∉ D) :
        Disjoint (partPoints R) (partPoints D) :=
      partPoints_disjoint (disjoint_left.mpr (fun _ hl => h _ hl))
    have hra := dis A (fun _ hl => (remainder_mem.mp hl).1)
    have hrb := dis B (fun _ hl => (remainder_mem.mp hl).2.1)
    have hrc := dis C (fun _ hl => (remainder_mem.mp hl).2.2)
    have hcost := two_pair_cost ha hb hab (union_subset (partPoints_subset R) (partPoints_subset C))
      (disjoint_union_left.mpr ⟨hra,hca⟩) (disjoint_union_left.mpr ⟨hrb,hcb⟩)
    have hg := (component_linked (mem_filter.mp hc).1).contribution hrc
    rw [card_partPoints,hn] at hg
    have hz : noncontacts (partPoints R) = 0 := by omega
    obtain ⟨T,ht,hall,_,hs⟩ := outside_survivors
      (show (∅ : Finset (E d)) ⊆ partPoints R from empty_subset _) 0
      (fun _ _ _ => Nat.zero_le _)
    rw [sdiff_empty] at ht
    rw [hz,card_empty] at hs
    have heq : T = partPoints R := eq_of_subset_of_card_le ht (by omega)
    rwa [heq] at hall

#print axioms path_edges
end ContactProofs.PaperA
