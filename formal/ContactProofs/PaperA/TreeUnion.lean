/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.TreeStage

/-! # Disjoint union counts in Lemma `j3:trees` -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {Z S U : Finset (E d)} {C : Finset Z}
variable {D : E d → Finset (E d)} {c x : E d}

theorem noncontacts_union_sum (hd : Disjoint S U) :
    noncontacts S + noncontacts U ≤ noncontacts (S ∪ U) := by
  induction U using Finset.induction_on with
  | empty => simp [noncontacts,contacts]
  | @insert x T hx ih =>
    have hn : x ∉ S := fun h => disjoint_left.mp hd h (mem_insert_self _ _)
    have hdis : Disjoint S T := disjoint_left.mpr
      fun _ h h' => disjoint_left.mp hd h (mem_insert_of_mem h')
    have he : S ∪ insert x T = insert x (S ∪ T) := by
      ext z
      simp only [mem_insert,mem_union]
      tauto
    rw [he,noncontacts_insert hx,noncontacts_insert (by simp [hn,hx])]
    have hh := ih hdis
    have hm := misses_mono (show T ⊆ S ∪ T from subset_union_right) x
    omega

variable {α : Type*} {L : Finset α} {f : α → Finset (E d)}

theorem biUnion_edges (hd : (↑L : Set α).PairwiseDisjoint f) :
    ∑ i ∈ L, noncontacts (f i) ≤ noncontacts (L.biUnion f) := by
  induction L using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    have hdis : Disjoint (f a) (T.biUnion f) := by
      refine disjoint_left.mpr ?_
      intro z hz hz'
      obtain ⟨b,hb,hb'⟩ := mem_biUnion.mp hz'
      have hn : a ≠ b := fun h => ha (h.symm ▸ hb)
      exact disjoint_left.mp (hd (mem_insert_self _ _) (mem_insert_of_mem hb) hn) hz hb'
    have ht : (↑T : Set α).PairwiseDisjoint f := by
      intro i hi j hj hn
      exact hd (mem_insert_of_mem hi) (mem_insert_of_mem hj) hn
    rw [biUnion_insert,sum_insert ha]
    exact (Nat.add_le_add le_rfl (ih ht)).trans (noncontacts_union_sum hdis)

theorem biUnion_misses (hd : (↑L : Set α).PairwiseDisjoint f) (x : E d) :
    misses (L.biUnion f) x = ∑ i ∈ L, misses (f i) x := by
  have he (A : Finset (E d)) : misses A x =
      ∑ y ∈ A, if dist x y = 1 then (0 : ℕ) else 1 := by
    have h : (∑ y ∈ A, if dist x y = 1 then (0:ℕ) else 1) =
        ∑ y ∈ A, if dist x y ≠ 1 then 1 else 0 := by
      refine sum_congr rfl fun y _ => ?_
      by_cases hy : dist x y = 1 <;> simp [hy]
    rw [h,← sum_filter,sum_const,smul_eq_mul,mul_one]
    try rfl
  simp_rw [he]
  exact sum_biUnion hd

/-- All intersections of the critical components with the block. -/
def branchUnion (Z B : Finset (E d)) :=
  (criticalParts (N Z)).biUnion (branchSet B)

theorem branches_disjoint (Z B : Finset (E d)) :
    (↑(criticalParts (N Z)) : Set (Finset Z)).PairwiseDisjoint (branchSet B) := by
  intro A ha C hc hn
  exact Disjoint.mono inter_subset_left inter_subset_left (partPoints_disjoint
    (components_disjoint (mem_filter.mp ha).1 (mem_filter.mp hc).1 hn))

theorem branchUnion_left (Z B : Finset (E d)) : branchUnion Z B ⊆ Z := by
  intro y hy
  obtain ⟨C,_,h⟩ := mem_biUnion.mp hy
  exact partPoints_subset C (mem_inter.mp h).1

theorem branchUnion_right (Z B : Finset (E d)) : branchUnion Z B ⊆ B := by
  intro y hy
  obtain ⟨_,_,h⟩ := mem_biUnion.mp hy
  exact (mem_inter.mp h).2

#print axioms biUnion_edges
#print axioms biUnion_misses

end ContactProofs.PaperA
