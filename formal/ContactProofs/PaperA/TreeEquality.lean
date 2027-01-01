/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.TreeCost

/-! # The equality case of the branch count -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA.TreeStage

variable {d : ℕ} {Z S U : Finset (E d)} {C : Finset Z}
variable {D : E d → Finset (E d)} {c x : E d}
variable (H : TreeStage Z S U D c)
include H
variable (he : noncontacts (central S D) + 3 ≤ (central S D).card + 2*(S \ Z).card)
include he

theorem equality_cost :
    (branchUnion Z (central S D)).card = noncontacts (branchUnion Z (central S D)) + 3 ∧
    AllTouch (S \ Z) ∧ ∀ x ∈ S \ Z, misses (branchUnion Z (central S D)) x = 3 := by
  obtain ⟨T,ht,ha,hm,hsize⟩ := survivors H.disjoint (fun _ => 3)
    (fun _ hx => H.three_misses hx)
  rw [sum_const,smul_eq_mul,← H.equality_cover he] at hsize
  have hh := H.branch_cost
  have hc : (central S D).card = (branchUnion Z (central S D)).card + (S \ Z).card :=
    (congrArg card (H.equality_cover he)).trans (card_union_of_disjoint H.disjoint)
  have ht' := card_le_card ht
  have heq : T = S \ Z := eq_of_subset_of_card_le ht (by omega)
  rw [heq] at ha hm
  exact ⟨by omega,ha,hm⟩

theorem tree (hc : C ∈ criticalParts (N Z)) :
    (branchSet (central S D) C).card = noncontacts (branchSet (central S D) C) + 1 := by
  let L := criticalParts (N Z)
  let f : Finset Z → Finset (E d) := branchSet (central S D)
  have hd : (↑L : Set (Finset Z)).PairwiseDisjoint f := branches_disjoint _ _
  have hh : ∀ C ∈ L, (f C).card ≤ noncontacts (f C) + 1 :=
    fun _ hc => (H.branch_linked hc).tree_bound
  have ht : (L.biUnion f).card = noncontacts (L.biUnion f) + 3 := (H.equality_cost he).1
  have hn : L.card = 3 := H.count
  have hsum : (∑ C ∈ L, (f C).card) = ∑ C ∈ L, (noncontacts (f C)+1) := by
    apply (sum_le_sum hh).antisymm
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,hn,← card_biUnion hd,ht]
    exact Nat.add_le_add_right (biUnion_edges hd) _
  exact (sum_eq_sum_iff_of_le hh).mp hsum C hc

theorem single_miss (hx : x ∈ S \ Z) (hc : C ∈ criticalParts (N Z)) :
    misses (branchSet (central S D) C) x = 1 := by
  have hh (A) (ha : A ∈ criticalParts (N Z)) := H.branch_miss hx ha
  have hm := (H.equality_cost he).2.2 x hx
  rw [branchUnion,biUnion_misses (branches_disjoint _ _)] at hm
  have h₁ : (∑ _A ∈ criticalParts (N Z), (1:ℕ)) = 3 := by simp [H.count]
  exact ((sum_eq_sum_iff_of_le hh).mp (h₁.trans hm.symm) C hc).symm

/-- Every miss in the full component is retained. -/
theorem full_single_miss (hx : x ∈ S \ Z) (hc : C ∈ criticalParts (N Z)) :
    misses (partPoints C) x = 1 := by
  have hh : (partPoints C).filter (fun y => dist x y ≠ 1) =
      (branchSet (central S D) C).filter (fun y => dist x y ≠ 1) := by
    ext y
    rw [mem_filter,mem_filter,branchSet,mem_inter]
    exact ⟨fun h => ⟨⟨h.1,H.retained hx hc h.1 h.2⟩,h.2⟩,
      fun h => ⟨h.1.1,h.2⟩⟩
  rw [misses,hh]
  exact H.single_miss he hx hc

#print axioms tree
#print axioms single_miss
#print axioms full_single_miss

end ContactProofs.PaperA.TreeStage
