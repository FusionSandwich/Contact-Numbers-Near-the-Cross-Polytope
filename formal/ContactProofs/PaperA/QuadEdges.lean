/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.QuadFrame
import ContactProofs.PaperA.PathEdges

/-! # The path and the remaining anchors in the five-edge section -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA.QuadFrame

open scoped RealInnerProductSpace
variable {d : ℕ} {Z O : Finset (E d)} {c x y : E d}
variable (F : QuadFrame Z)

def anchors := remainderPoints F.A F.B F.C \ F.D

theorem anchor_mem {l : Z} :
    l ∈ F.anchors ↔ l ∉ F.A ∧ l ∉ F.B ∧ l ∉ F.C ∧ l ∉ F.D := by
  rw [anchors,mem_sdiff,remainder_mem]
  tauto

theorem anchor_count (H : QuadData Z O c) (hn : F.D.card = 3) :
    (F.anchors.card : ℝ) = d - (5:ℝ) := by
  have hsub : F.D ⊆ remainderPoints F.A F.B F.C := by
    intro i hi
    exact remainder_mem.mpr
      ⟨fun h => disjoint_left.mp (crit_disjoint F.a.crit F.crit F.ad) h hi,
       fun h => disjoint_left.mp (crit_disjoint F.b.crit F.crit F.bd) h hi,
       fun h => disjoint_left.mp (crit_disjoint F.f.crit F.crit F.cd) h hi⟩
  have hdim := H.dim
  have he : F.anchors.card + 5 = d := by
    rw [anchors,card_sdiff_of_subset hsub,remainder_card F.a F.b F.f.crit F.ab F.ac F.bc,
      F.f.card,H.size,hn]
    omega
  exact eq_sub_of_add_eq (by exact_mod_cast he)

theorem three_pair_cost {T : Finset (E d)} (ht : T ⊆ Z)
    (ha : Disjoint T (partPoints F.A)) (hb : Disjoint T (partPoints F.B))
    (hc : Disjoint T (partPoints F.C)) : noncontacts T + 3 ≤ noncontacts Z := by
  have hca := partPoints_disjoint (crit_disjoint F.a.crit F.f.crit F.ac).symm
  have hcb := partPoints_disjoint (crit_disjoint F.b.crit F.f.crit F.bc).symm
  have ht' := two_pair_cost F.a F.b F.ab (union_subset ht (partPoints_subset F.C))
    (disjoint_union_left.mpr ⟨ha,hca⟩) (disjoint_union_left.mpr ⟨hb,hcb⟩)
  have hg := (component_linked (mem_filter.mp F.f.crit).1).contribution hc
  rw [card_partPoints,F.f.card] at hg
  omega

theorem path_edges (H : QuadData Z O c) (hn : F.D.card = 3) :
    (∃ p ∈ F.D, ∃ q ∈ F.D, p ≠ q ∧ dist p.val q.val = 1) ∧
    AllTouch (partPoints F.anchors) := by
  have hda := partPoints_disjoint (crit_disjoint F.a.crit F.crit F.ad).symm
  have hdb := partPoints_disjoint (crit_disjoint F.b.crit F.crit F.bd).symm
  have hdc := partPoints_disjoint (crit_disjoint F.f.crit F.crit F.cd).symm
  have he := H.edges
  constructor
  · have hcost := F.three_pair_cost (partPoints_subset F.D) hda hdb hdc
    have hpos : 0 < contacts (partPoints F.D) := by
      unfold noncontacts at hcost he
      rw [card_partPoints,hn,show Nat.choose 3 2 = 3 by decide] at hcost
      omega
    unfold contacts at hpos
    obtain ⟨⟨x,y⟩,hxy⟩ := card_pos.mp (Nat.pos_of_ne_zero (by
      intro h
      rw [h] at hpos
      omega) : 0 < ((partPoints F.D).offDiag.filter (fun t => dist t.1 t.2 = 1)).card)
    obtain ⟨hm,hd⟩ := mem_filter.mp hxy
    obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hm
    change x ∈ partPoints F.D at hx
    change y ∈ partPoints F.D at hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    exact ⟨p,hp,q,hq,fun h => hne (congrArg (fun t : Z => t.val) h),hd⟩
  · let R := F.anchors
    have dis (D : Finset Z) (h : ∀ l ∈ R, l ∉ D) :
        Disjoint (partPoints R) (partPoints D) :=
      partPoints_disjoint (disjoint_left.mpr (fun _ hl => h _ hl))
    have hra := dis F.A (fun _ hl => (F.anchor_mem.mp hl).1)
    have hrb := dis F.B (fun _ hl => (F.anchor_mem.mp hl).2.1)
    have hrc := dis F.C (fun _ hl => (F.anchor_mem.mp hl).2.2.1)
    have hrd := dis F.D (fun _ hl => (F.anchor_mem.mp hl).2.2.2)
    have hcost := F.three_pair_cost (union_subset (partPoints_subset R) (partPoints_subset F.D))
      (disjoint_union_left.mpr ⟨hra,hda⟩) (disjoint_union_left.mpr ⟨hrb,hdb⟩)
      (disjoint_union_left.mpr ⟨hrc,hdc⟩)
    have hg := (component_linked (mem_filter.mp F.crit).1).contribution hrd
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

end ContactProofs.PaperA.QuadFrame
