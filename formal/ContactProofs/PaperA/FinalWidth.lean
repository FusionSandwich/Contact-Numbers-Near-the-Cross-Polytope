/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FinalCases
import ContactProofs.PaperA.SectionData

/-! # The original heavy component and the terminal sphere -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {X : Finset (E d)}

namespace FinalStage
variable (F : FinalStage X)

abbrev O := X \ F.Z
abbrev W := X \ F.A.U

theorem root_heavy : HeavyPart X F.A.U := by
  have h := F.A.del.root
  rwa [F.initial] at h

theorem sphere : OnSphere F.Z F.c := slice_sphere X F.c
theorem sub_X : F.Z ⊆ X := slice_subset X F.c
theorem sep_Z : Separated F.Z := separated_subset F.sep F.sub_X

theorem off {x : E d} (hx : x ∈ F.O) : dist x F.c ^ 2 ≠ 1/2 :=
  fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩)

theorem sep_out {x : E d} (hx : x ∈ F.O) (y : E d) (hy : y ∈ F.Z) : 1 ≤ dist x y :=
  F.sep (mem_sdiff.mp hx).1 (F.sub_X hy) (fun h => (mem_sdiff.mp hx).2 (h ▸ hy))

theorem pos {x : E d} (hx : x ∈ F.O) : 0 < excess F.c x :=
  sub_pos.mpr (F.sphere.radius_gt F.sep_Z (by rw [F.count]; decide) (F.off hx) (F.sep_out hx))

theorem outside_size : F.O.card = d := by
  rw [O,card_sdiff_of_subset F.sub_X,F.size,F.section_size]
  omega

theorem inside {C : Finset F.Z} (hc : C ∈ criticalParts (N F.Z)) :
    partPoints C ⊆ F.A.U :=
  F.root_heavy.intact F.sep F.sep_Z hc ((partPoints_subset C).trans F.sub_X)

theorem outside_inside : F.O ⊆ F.A.U := by
  intro x hx
  obtain ⟨C,hc⟩ := card_pos.mp (show 0 < (criticalParts (N F.Z)).card by rw [F.count]; decide)
  obtain ⟨i,hi,hn⟩ := F.sphere.misses_critical F.sep_Z (F.off hx) hc
  apply F.root_heavy.closed (F.inside hc ((mem_partPoints i).mpr hi)) (mem_sdiff.mp hx).1
  rw [dist_comm]
  exact lt_of_le_of_ne (F.sep_out hx _ i.property) (Ne.symm hn)

theorem anchors : F.W ⊆ F.Z := by
  intro z hz
  obtain ⟨h,hn⟩ := mem_sdiff.mp hz
  exact Classical.byContradiction fun h' => hn (F.outside_inside (mem_sdiff.mpr ⟨h,h'⟩))

theorem anchor_size : F.W.card = F.w := by
  have hw := F.width
  rw [W,card_sdiff_of_subset F.root_heavy.subset]
  omega

theorem touch_anchor {x y : E d} (hx : x ∈ F.O) (hy : y ∈ F.W) : dist x y = 1 :=
  F.root_heavy.touches F.sep (F.outside_inside hx) hy

theorem part_disjoint :
    (↑(criticalParts (N F.Z)) : Set (Finset F.Z)).PairwiseDisjoint partPoints := by
  intro C hc D hd hn
  exact partPoints_disjoint (crit_disjoint hc hd hn)

theorem part_cover :
    (criticalParts (N F.Z)).biUnion partPoints ⊆ F.Z \ F.W := by
  intro z hz
  obtain ⟨C,hc,h⟩ := mem_biUnion.mp hz
  exact mem_sdiff.mpr ⟨partPoints_subset C h,fun h' => (mem_sdiff.mp h').2 (F.inside hc h)⟩

theorem full_parts {r : ℕ} (hw : F.w + 3*r = d+3)
    (h : ∀ C ∈ criticalParts (N F.Z), r ≤ C.card) :
    (∀ C ∈ criticalParts (N F.Z), C.card = r) ∧
    (criticalParts (N F.Z)).biUnion partPoints = F.Z \ F.W := by
  have hn : (F.Z \ F.W).card = 3*r := by
    rw [card_sdiff_of_subset F.anchors,F.anchor_size,F.section_size]
    omega
  have hd : ((criticalParts (N F.Z)).biUnion partPoints).card =
      ∑ C ∈ criticalParts (N F.Z), C.card := by
    rw [card_biUnion F.part_disjoint]
    simp only [card_partPoints]
  have hlo := sum_le_sum h
  have hhi := card_le_card F.part_cover
  have hc : (∑ _C ∈ criticalParts (N F.Z), r) = 3*r := by
    rw [sum_const,smul_eq_mul,F.count]
  have he : (∑ _C ∈ criticalParts (N F.Z), r) =
      ∑ C ∈ criticalParts (N F.Z), C.card := by omega
  exact ⟨fun C hC => ((sum_eq_sum_iff_of_le h).mp he C hC).symm,
    eq_of_subset_of_card_le F.part_cover (by omega)⟩

end FinalStage
#print axioms FinalStage.outside_inside
#print axioms FinalStage.full_parts

end ContactProofs.PaperA
