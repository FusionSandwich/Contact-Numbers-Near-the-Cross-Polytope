/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.BranchDegree

/-! # Lemma `j3:trees` -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

/-- A tree is expressed by connectivity and the equality between its
order and one plus its size. The three vertex sets are disjoint by
`branches_disjoint`. The last miss count refers to the full component. -/
def TreesLemma : Prop :=
  ∀ d : ℕ, ∀ Z S U : Finset (E d), ∀ D : E d → Finset (E d), ∀ c : E d,
    TreeStage Z S U D c →
    let B := central S D
    let O := S \ Z
    B.card + 2*O.card ≤ noncontacts B + 3 ∧
    (noncontacts B + 3 = B.card + 2*O.card → 3 ≤ O.card →
      (∀ y ∈ B, (neighbors B y).card ≤ 3) →
      B = branchUnion Z B ∪ O ∧ AllTouch O ∧
        ∀ C ∈ criticalParts (N Z), let T := branchSet B C
          Linked T ∧ T.card = noncontacts T + 1 ∧
          (∀ x ∈ O, misses T x = 1 ∧ misses (partPoints C) x = 1) ∧
          (T.filter fun x => (neighbors B x).card = 3).card + 2 = O.card ∧
          ∀ x ∈ T, (neighbors B x).card = 2 ∨ (neighbors B x).card = 3)

theorem trees_lemma : TreesLemma := by
  intro d Z S U D c H
  refine ⟨H.excess_lower,?_⟩
  intro he hm hu
  refine ⟨H.equality_cover he.le,(H.equality_cost he.le).2.1,?_⟩
  intro C hc
  exact ⟨H.branch_linked hc,H.tree he.le hc,
    fun _ hx => ⟨H.single_miss he.le hx hc,H.full_single_miss he.le hx hc⟩,
    H.branch_degrees he.le hm hu hc⟩

#print axioms trees_lemma

end ContactProofs.PaperA
