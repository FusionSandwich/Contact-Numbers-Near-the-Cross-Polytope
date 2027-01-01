/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.SixSubset
import ContactProofs.PaperA.Segment
import ContactProofs.PaperA.Geometry

/-! # The diameter and unit segment constraints on twelve points -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {X U L : Finset (E 6)} {x y : E 6}

theorem low_pair_bound (hX : Separated X) (hn : X.card = 15)
    (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y)
    (ha : (neighbors X x).card ≤ 4) (hb : (neighbors X y).card ≤ 4) :
    dist x y ^ 2 ≤ 2 := by
  by_cases ht : dist x y = 1
  · rw [ht]; norm_num
  have hlt := lt_of_le_of_ne (hX hx hy hxy) (Ne.symm ht)
  let B := X \ (neighbors X x ∪ neighbors X y)
  have hsub : neighbors X x ∪ neighbors X y ⊆ X :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have hc : 6 + 1 ≤ B.card := by
    unfold B
    rw [card_sdiff_of_subset hsub]
    have := card_union_le (neighbors X x) (neighbors X y)
    omega
  have hx' : x ∈ neighbors X y := neighbor_mem.mpr ⟨hx,by rwa [dist_comm]⟩
  have hy' : y ∈ neighbors X x := neighbor_mem.mpr ⟨hy,hlt⟩
  refine common_pair (separated_subset hX (show B ⊆ X from sdiff_subset)) hc ?_ ?_
  · intro b hb'
    obtain ⟨hb',hn'⟩ := mem_sdiff.mp hb'
    have hne : x ≠ b := fun e => hn' (mem_union_right _ (e ▸ hx'))
    exact le_antisymm (le_of_not_gt fun hg =>
      hn' (mem_union_left _ (neighbor_mem.mpr ⟨hb',hg⟩))) (hX hx hb' hne)
  · intro b hb'
    obtain ⟨hb',hn'⟩ := mem_sdiff.mp hb'
    have hne : y ≠ b := fun e => hn' (mem_union_left _ (e ▸ hy'))
    exact le_antisymm (le_of_not_gt fun hg =>
      hn' (mem_union_right _ (neighbor_mem.mpr ⟨hb',hg⟩))) (hX hy hb' hne)

theorem FinalStage.six_segment (F : FinalStage X) (hw : F.w = 2)
    (he : noncontacts F.Q.B = F.Q.B.card+6) :
    ∃ L : Finset (E 6), L.card = 12 ∧ Separated L ∧
      (∀ x ∈ L, ∀ y ∈ L, x ≠ y → dist x y ^ 2 ≤ 2) ∧
      ∃ p n, SegmentSphere L p n := by
  obtain ⟨L,hL,hn,hd⟩ := F.six_subset hw he
  have hs := hL.trans F.root_heavy.subset
  refine ⟨L,hn,separated_subset F.sep hs,
    fun _ hx _ hy h => low_pair_bound F.sep F.size (hs hx) (hs hy) h (hd _ hx) (hd _ hy),?_⟩
  have hw' : F.W.card = 2 := F.anchor_size.trans hw
  obtain ⟨a,b,hab,h⟩ := card_eq_two.mp hw'
  have ha : a ∈ F.W := by simp [h]
  have hb : b ∈ F.W := by simp [h]
  have ht : dist b a = 1 := by
    by_contra hne
    obtain ⟨_,hu,hx,_⟩ := F.six_graph hw he
    have hnot : b ∉ insert a F.A.U := fun h' =>
      (mem_insert.mp h').elim (Ne.symm hab) (mem_sdiff.mp hb).2
    have hi : insert b (insert a F.A.U) ⊆ X :=
      insert_subset (mem_sdiff.mp hb).1 (insert_subset (mem_sdiff.mp ha).1 F.root_heavy.subset)
    have hh := noncontacts_step hnot ⟨a,mem_insert_self _ _,hne⟩
    have hk := noncontacts_mono (subset_insert a F.A.U)
    have hl := noncontacts_mono hi
    omega
  exact SegmentSphere.make (fun _ hz => F.root_heavy.touches F.sep (hL hz) hb)
    (fun _ hz => F.root_heavy.touches F.sep (hL hz) ha) ht

#print axioms low_pair_bound
#print axioms FinalStage.six_segment

end ContactProofs.PaperA
