/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FinalTrees

/-! # Two outsiders making different choices in all three path components -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

open scoped RealInnerProductSpace
variable {d : ℕ} {X : Finset (E d)} {F : FinalStage X} {x y : E d}

namespace FinalStage
abbrev PO (G : FinalStage X) := G.P.S \ G.Z
abbrev Cs (G : FinalStage X) := criticalParts (N G.Z)

theorem po_sub (G : FinalStage X) : G.PO ⊆ G.O :=
  fun _ hx => mem_sdiff.mpr ⟨G.P.sub (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩

theorem five_choice (hw : F.w+6 = d) (hx : x ∈ F.PO) {C : Finset F.Z} (hc : C ∈ F.Cs) :
    ∃! i : F.Z, i ∈ C ∧ dist x i.val ≠ 1 := by
  have hm := ((F.five_structure hw).2.2 C hc).2.2.2 x hx
  obtain ⟨z,hz⟩ := card_eq_one.mp (show ((partPoints C).filter
    (fun t => dist x t ≠ 1)).card = 1 from hm)
  obtain ⟨i,hi,he⟩ := F.sphere.misses_critical F.sep_Z (F.off (F.po_sub hx)) hc
  refine ⟨i,⟨hi,he⟩,?_⟩
  rintro j ⟨hj,hj'⟩
  have ht (k : F.Z) (hk : k ∈ C) (hh : dist x k.val ≠ 1) : k.val = z := by
    apply mem_singleton.mp
    rw [← hz]
    exact mem_filter.mpr ⟨(mem_partPoints k).mpr hk,hh⟩
  exact Subtype.ext ((ht _ hj hj').trans (ht _ hi he).symm)

theorem five_fibre (hw : F.w+6 = d) {z : E d} (hz : z ∈ branchUnion F.Z F.P.B) :
    (F.PO.filter fun u => dist u z ≠ 1).card ≤ 2 := by
  obtain ⟨C,hc,hz⟩ := mem_biUnion.mp hz
  obtain ⟨H,hn⟩ := F.level_five
  have he := F.low_width hw
  have hl : noncontacts F.P.B + 3 ≤ F.P.B.card + 2*(F.P.S \ F.Z).card := by omega
  have hd := F.pq.max_three F.deep rfl (by decide) (by omega)
  have hh := (H.branch_degrees hl (by omega) hd hc).1
  have ht : 2 ≤ (branchSet F.P.B C).card := by
    have hi := card_filter_le (branchSet F.P.B C) (fun x => (neighbors F.P.B x).card = 3)
    change ((branchSet F.P.B C).filter fun x => (neighbors F.P.B x).card = 3).card + 2 =
      (F.P.S \ F.Z).card at hh
    omega
  have hp : 0 < (neighbors (branchSet F.P.B C) z).card :=
    card_pos.mpr ((H.branch_linked hc).has_neighbor ht hz)
  have hs : (neighbors F.P.B z).card = (neighbors (branchSet F.P.B C) z).card +
      ∑ u ∈ F.PO, if dist u z ≠ 1 then 1 else 0 := H.split_degree hc hz
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one] at hs
  have hu := hd z (mem_inter.mp hz).2
  omega

/-- Each of the three missed vertices can be shared by at most one
other outsider. There are four other outsiders. -/
theorem five_different (hw : F.w+6 = d) :
    ∃ x ∈ F.PO, ∃ y ∈ F.PO, x ≠ y ∧
      ∀ C ∈ F.Cs, ∀ i ∈ C, dist x i.val ≠ 1 → dist y i.val = 1 := by
  obtain ⟨H,hn⟩ := F.level_five
  have he := F.low_width hw
  have hl : noncontacts F.P.B + 3 ≤ F.P.B.card + 2*(F.P.S \ F.Z).card := by omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < F.PO.card by change 0 < (F.P.S \ F.Z).card; omega)
  let A := (branchUnion F.Z F.P.B).filter fun z => dist x z ≠ 1
  let f := fun z => (F.PO.filter fun u => dist u z ≠ 1).erase x
  have h₁ : A.card = 3 := (H.equality_cost hl).2.2 x hx
  have h₂ (z) (hz : z ∈ A) : (f z).card ≤ 1 := by
    obtain ⟨hz,h⟩ := mem_filter.mp hz
    have hm := five_fibre hw hz
    unfold f
    rw [card_erase_of_mem (mem_filter.mpr ⟨hx,h⟩)]
    omega
  have hu : (A.biUnion f).card ≤ 3 := by
    apply (card_biUnion_le).trans
    refine (sum_le_sum h₂).trans ?_
    simp [h₁]
  have hno : ¬ F.PO.erase x ⊆ A.biUnion f := by
    intro hs
    have ht := card_le_card hs
    rw [card_erase_of_mem hx,show F.PO.card = 5 from hn] at ht
    omega
  have hex : ∃ y ∈ F.PO.erase x, y ∉ A.biUnion f := by
    by_contra! hg
    exact hno (fun {y} hy => hg y hy)
  obtain ⟨y,hy,hout⟩ := hex
  obtain ⟨hyx,hy⟩ := mem_erase.mp hy
  refine ⟨x,hx,y,hy,hyx.symm,?_⟩
  intro C hc i hi hi'
  by_contra hmiss
  have hv := (mem_partPoints i).mpr hi
  have hb : i.val ∈ branchUnion F.Z F.P.B :=
    mem_biUnion.mpr ⟨C,hc,mem_inter.mpr ⟨hv,H.retained hx hc hv hi'⟩⟩
  exact hout (mem_biUnion.mpr ⟨i.val,mem_filter.mpr ⟨hb,hi'⟩,
    mem_erase.mpr ⟨hyx,mem_filter.mpr ⟨hy,hmiss⟩⟩⟩)

end FinalStage
#print axioms FinalStage.five_choice
#print axioms FinalStage.five_different

end ContactProofs.PaperA
