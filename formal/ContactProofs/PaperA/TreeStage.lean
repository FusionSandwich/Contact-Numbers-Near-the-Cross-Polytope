/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Intact
import ContactProofs.PaperA.DepthStep
import ContactProofs.PaperA.DimensionBudget

/-! # Persistent subsets of the final sphere and its outsiders -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {Z S U : Finset (E d)} {C : Finset Z}
variable {D : E d → Finset (E d)} {c x : E d}

/-- The current block in Section three_trees. Z stays fixed until
the last outsider is removed. -/
structure TreeStage {d : ℕ} (Z S U : Finset (E d)) (D : E d → Finset (E d))
    (c : E d) : Prop where
  del : Deletions S U D
  sub : Z ⊆ S
  sphere : OnSphere Z c
  off : ∀ x ∈ S \ Z, dist x c ^ 2 ≠ 1/2
  count : (criticalParts (N Z)).card = 3
  two : 2 ≤ (S \ Z).card

/-- The part of a given critical component retained in the block. -/
def branchSet {d : ℕ} {Z : Finset (E d)} (B : Finset (E d)) (C : Finset Z) :=
  partPoints C ∩ B

namespace TreeStage
variable (H : TreeStage Z S U D c)
include H

theorem sep : Separated Z := separated_subset H.del.sep H.sub

theorem adjacent (hx : x ∈ S \ Z) (hc : C ∈ criticalParts (N Z)) :
    ∃ y ∈ partPoints C, 1 < dist x y := by
  obtain ⟨i,hi,hd⟩ := H.sphere.misses_critical H.sep (H.off _ hx) hc
  have hne : x ≠ i.val := fun h => (mem_sdiff.mp hx).2 (h.symm ▸ i.property)
  exact ⟨i.val,(mem_partPoints i).mpr hi,
    lt_of_le_of_ne (H.del.sep (mem_sdiff.mp hx).1 (H.sub i.property) hne) (Ne.symm hd)⟩

theorem survives (v : E d) :
    ∃ A ∈ criticalParts (N Z), v ∉ partPoints A := by
  obtain ⟨A,ha,B,hb,hn⟩ := one_lt_card.mp (show 1 < (criticalParts (N Z)).card by rw [H.count]; decide)
  by_cases h : v ∈ partPoints A
  · exact ⟨B,hb,disjoint_left.mp (partPoints_disjoint
      (components_disjoint (mem_filter.mp ha).1 (mem_filter.mp hb).1 hn)) h⟩
  · exact ⟨A,ha,h⟩

/-- After any other deletion, x is joined to an intact critical part. -/
theorem outside : S \ Z ⊆ central S D := by
  intro x hx
  refine mem_filter.mpr ⟨(mem_sdiff.mp hx).1,?_⟩
  intro v hv hne
  obtain ⟨A,ha,hn⟩ := H.survives v
  have hsub : partPoints A ⊆ S.erase v := subset_erase.mpr
    ⟨(partPoints_subset A).trans H.sub,hn⟩
  obtain ⟨y,hy,he⟩ := H.adjacent hx ha
  have hy' := (H.del.after v hv).intact (H.del.erase_sep v) H.sep ha hsub hy
  exact (H.del.after v hv).closed hy'
    (mem_erase.mpr ⟨hne,(mem_sdiff.mp hx).1⟩) (by rwa [dist_comm])

theorem retained (hx : x ∈ S \ Z) (hc : C ∈ criticalParts (N Z))
    {y : E d} (hy : y ∈ partPoints C) (he : dist x y ≠ 1) : y ∈ central S D := by
  have hs := (mem_sdiff.mp hx).1
  have hsub : partPoints C ⊆ S.erase x :=
    subset_erase.mpr ⟨(partPoints_subset C).trans H.sub,
      fun h => (mem_sdiff.mp hx).2 (partPoints_subset C h)⟩
  have hh := (H.del.after x hs).intact (H.del.erase_sep x) H.sep hc hsub hy
  have hne : x ≠ y := (mem_erase.mp (hsub hy)).1.symm
  exact H.del.family.central_neighbor (H.outside hx) hh
    (lt_of_le_of_ne (H.del.sep hs (mem_of_mem_erase (hsub hy)) hne) (Ne.symm he))

theorem branch_hit (hx : x ∈ S \ Z) (hc : C ∈ criticalParts (N Z)) :
    ∃ y ∈ branchSet (central S D) C, 1 < dist x y := by
  obtain ⟨y,hy,h⟩ := H.adjacent hx hc
  exact ⟨y,mem_inter.mpr ⟨hy,H.retained hx hc hy h.ne'⟩,h⟩

end TreeStage
#print axioms TreeStage.outside
#print axioms TreeStage.retained

end ContactProofs.PaperA
