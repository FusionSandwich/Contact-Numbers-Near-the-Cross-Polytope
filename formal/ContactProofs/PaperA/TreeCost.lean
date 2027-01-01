/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.TreeUnion
import ContactProofs.PaperA.BranchConnected
import ContactProofs.PaperA.StrictGrowth

/-! # Cycle count for three critical components -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA.TreeStage

variable {d : ℕ} {Z S U : Finset (E d)} {C : Finset Z}
variable {D : E d → Finset (E d)} {c x : E d}
variable (H : TreeStage Z S U D c)
include H

theorem branch_cost :
    (branchUnion Z (central S D)).card ≤ noncontacts (branchUnion Z (central S D)) + 3 := by
  let L := criticalParts (N Z)
  let f : Finset Z → Finset (E d) := branchSet (central S D)
  have hd : (↑L : Set (Finset Z)).PairwiseDisjoint f := branches_disjoint _ _
  have hh : ∀ C ∈ L, (f C).card ≤ noncontacts (f C) + 1 :=
    fun _ hc => (H.branch_linked hc).tree_bound
  have he := sum_le_sum hh
  have hl : L.card = 3 := H.count
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,hl] at he
  change (L.biUnion f).card ≤ noncontacts (L.biUnion f) + 3
  rw [card_biUnion hd]
  exact he.trans (Nat.add_le_add_right (biUnion_edges hd) _)

theorem branch_miss (hx : x ∈ S \ Z) (hc : C ∈ criticalParts (N Z)) :
    1 ≤ misses (branchSet (central S D) C) x := by
  obtain ⟨y,hy,he⟩ := H.branch_hit hx hc
  exact card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,he.ne'⟩⟩

theorem three_misses (hx : x ∈ S \ Z) :
    3 ≤ misses (branchUnion Z (central S D)) x := by
  rw [branchUnion,biUnion_misses (branches_disjoint _ _)]
  have h := sum_le_sum (s := criticalParts (N Z))
    (fun C hc => H.branch_miss hx hc)
  rwa [sum_const,smul_eq_mul,mul_one,H.count] at h

theorem disjoint : Disjoint (branchUnion Z (central S D)) (S \ Z) :=
  disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (branchUnion_left _ _ h)

/-- The three branches and their 3m incident edges give the lower
bound before adding any further central vertices. -/
theorem skeleton_cost :
    let T := branchUnion Z (central S D) ∪ (S \ Z)
    T.card + 2*(S \ Z).card ≤ noncontacts T + 3 := by
  have he := noncontacts_union H.disjoint (k := 3) (fun _ hx => H.three_misses hx)
  have hh := H.branch_cost
  try dsimp only
  rw [card_union_of_disjoint H.disjoint]
  omega

theorem skeleton_sub : branchUnion Z (central S D) ∪ (S \ Z) ⊆ central S D :=
  union_subset (branchUnion_right _ _) H.outside

theorem excess_lower :
    (central S D).card + 2*(S \ Z).card ≤ noncontacts (central S D) + 3 := by
  obtain ⟨x,hx⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) H.two)
  have hm := H.del.family.central_linked.cycle_mono H.skeleton_sub
    ⟨x,mem_union_right _ hx⟩
  have he := H.skeleton_cost
  try dsimp only at he
  omega

theorem equality_cover
    (he : noncontacts (central S D) + 3 ≤ (central S D).card + 2*(S \ Z).card) :
    central S D = branchUnion Z (central S D) ∪ (S \ Z) := by
  refine Subset.antisymm ?_ H.skeleton_sub
  by_contra hn
  have hh := H.del.strict_growth H.skeleton_sub
    (H.two.trans (card_le_card subset_union_right)) hn
  have hs := H.skeleton_cost
  try dsimp only at hs
  omega

#print axioms excess_lower
#print axioms equality_cover

end ContactProofs.PaperA.TreeStage
