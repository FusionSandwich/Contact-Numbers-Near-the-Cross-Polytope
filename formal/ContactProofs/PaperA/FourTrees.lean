/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.TreeCut
import ContactProofs.PaperA.PetersenBuild
import ContactProofs.PaperA.PetersenCount
import ContactProofs.PaperA.Three

/-! # Exclusion of four outsiders with excess five

This closes the last case of the value at 2d+3 points in dimensions six
and seven. -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {X : Finset (E d)}

namespace FinalStage
variable (F : FinalStage X)

/-- The attachment vertex of a point in the original heavy component of Q. -/
def footMap (i : F.Z) : E d :=
  if i.val ∈ F.Q.U then F.Q.del.family.project i.val else i.val

theorem four_data (hw : d ≤ F.w+5) (he : noncontacts F.Q.B = F.Q.B.card+5) :
    Nonempty (FourData F.Z (F.Q.S \ F.Z) F.c) := by
  obtain ⟨H,hn⟩ := F.level_four
  have hl : noncontacts F.Q.B + 3 ≤ F.Q.B.card + 2*(F.Q.S \ F.Z).card := by omega
  have hu := F.qr.max_three F.deep rfl (by decide) (by omega)
  have hsub : F.Q.S \ F.Z ⊆ F.O := fun x hx =>
    mem_sdiff.mpr ⟨F.Q.sub (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
  have hB := H.outside
  have hU := F.Q.del.family.subset
  have hself {x : E d} (hx : x ∈ F.Q.S \ F.Z) : F.Q.del.family.project x = x :=
    F.Q.del.family.project_self (hB hx)
  -- a light vertex of the block would be a vertex of a retained tree
  have hlight (i : F.Z) (hi : piece (N F.Z) i ∉ criticalParts (N F.Z)) : i.val ∉ F.Q.B := by
    intro h
    have hc := H.equality_cover hl
    change F.Q.B = _ at hc
    rw [hc] at h
    rcases mem_union.mp h with h|h
    · obtain ⟨C,hC,hiC⟩ := mem_biUnion.mp h
      apply hi
      rw [piece_eq (mem_filter.mp hC).1 ((mem_partPoints i).mp (mem_inter.mp hiC).1)]
      exact hC
    · exact (mem_sdiff.mp h).2 i.property
  refine ⟨{
    sphere := F.sphere
    sep := F.sep_Z
    size := F.section_size
    count := F.count
    four := hn
    touch := (H.equality_cost hl).2.1
    pos := fun x hx => F.pos (hsub hx)
    apart := fun x hx i => F.sep_out (hsub hx) _ i.property
    one := ?_
    cut := ?_
    foot := F.footMap
    foot_out := ?_
    foot_edge := ?_
    anchors := univ.filter fun i : F.Z => i.val ∈ F.W
    anchor_light := ?_
    anchor_touch := ?_
    spare := ?_ }⟩
  · intro x hx C hC
    have h := H.full_single_miss hl hx hC
    obtain ⟨y,hy⟩ := card_eq_one.mp h
    have hy' := mem_filter.mp (show y ∈ (partPoints C).filter fun y => dist x y ≠ 1 by
      rw [hy]; exact mem_singleton_self _)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy'.1
    refine ⟨i,⟨hi,hy'.2⟩,?_⟩
    rintro j ⟨hj,hd⟩
    have : j.val ∈ (partPoints C).filter fun y => dist x y ≠ 1 :=
      mem_filter.mpr ⟨(mem_partPoints j).mpr hj,hd⟩
    rw [hy,mem_singleton] at this
    exact Subtype.ext this
  · intro C hC
    exact H.cut hl hn hu hC
  · intro x hx i hi hd
    have hxU := hU (hB hx)
    have hiS := H.sub i.property
    have hlt : 1 < dist x i.val :=
      lt_of_le_of_ne (F.sep_out (hsub hx) _ i.property) (Ne.symm hd)
    have hiU : i.val ∈ F.Q.U := F.Q.del.root.closed hxU hiS hlt
    rw [footMap,if_pos hiU]
    by_contra hne
    have h := F.Q.del.family.crossing hiU hxU (by rwa [dist_comm]) (by rwa [hself hx])
    exact hlight i hi (h ▸ (F.Q.del.family.project_spec hiU).1)
  · intro i j hi hd hO
    have hiU : i.val ∈ F.Q.U := by
      by_contra h
      rw [footMap,if_neg h] at hO
      exact (mem_sdiff.mp hO).2 i.property
    by_cases hne : i.val = j.val
    · rw [Subtype.ext hne]
    have hlt : 1 < dist i.val j.val :=
      lt_of_le_of_ne (F.sep_Z i.property j.property hne) (Ne.symm hd)
    have hjU := F.Q.del.root.closed hiU (H.sub j.property) hlt
    rw [footMap,footMap,if_pos hiU,if_pos hjU]
    by_contra h
    have hh := F.Q.del.family.crossing hiU hjU hlt (Ne.symm h)
    exact hlight i hi (hh ▸ (F.Q.del.family.project_spec hiU).1)
  · intro i hi hc
    exact (mem_sdiff.mp (mem_filter.mp hi).2).2
      (F.inside hc ((mem_partPoints i).mpr (self_mem_piece _ _)))
  · intro x hx i hi
    exact F.touch_anchor (hsub hx) (mem_filter.mp hi).2
  · have : (univ.filter fun i : F.Z => i.val ∈ F.W).card = F.W.card := by
      rw [← card_image_of_injective _ Subtype.val_injective]
      congr 1
      ext y
      rw [mem_image]
      constructor
      · rintro ⟨i,hi,rfl⟩; exact (mem_filter.mp hi).2
      · intro h; exact ⟨⟨y,F.anchors h⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
    rw [this,F.anchor_size,F.section_size]
    omega

end FinalStage

/-- The case of Section three_trees that was left open in `three_of_cases`. -/
theorem four_trees_case : FourTreesCase := by
  intro d X F hw _ he
  obtain ⟨H⟩ := F.four_data hw he
  obtain ⟨D,⟨R⟩,hD⟩ := H.recovered
  refine R.impossible F.dim F.size F.sep ?_ F.sparse.1
  refine union_subset (hD.trans (union_subset F.sub_X (sdiff_subset.trans F.Q.sub))) ?_
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact F.sub_X i.property

/-- Theorem `th:three` in every dimension at least five. -/
theorem three_all : ∀ d : ℕ, 5 ≤ d → IsMaxContacts d (2*d+3) (Values.twoDPlusThreeValue d) :=
  three_of_cases four_trees_case

#print axioms three_all

end ContactProofs.PaperA
