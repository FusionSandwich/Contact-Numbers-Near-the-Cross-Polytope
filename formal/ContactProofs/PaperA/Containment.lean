/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.OutsideData
import ContactProofs.PaperA.ExceptionCopy
import ContactProofs.PaperA.PairCase
import ContactProofs.PaperA.PathCase

/-! # Theorem `th:contain` -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

/-- The full statement of Theorem `th:contain`. -/
def Containment : Prop :=
  ∀ d : ℕ, 5 ≤ d → ∀ X : Finset (E d), X.card = 2*d + 2 → Separated X →
    noncontacts X ≤ 3*d + 1 → ContainsCross X ∨ ExceptionalCopy X

/-- The two remaining geometric subcases, with a specified sphere centre. -/
def FourEdgeClassification : Prop :=
  ∀ d : ℕ, ∀ X : Finset (E d), X.card = 2*d + 2 → Separated X →
    ∀ c : E d, FourEdges X c → ContainsCross X ∨ ExceptionalCopy X

/-- Reduction to the four-edge classification. -/
theorem containment_of_four (h : FourEdgeClassification) : Containment := by
  intro d hd X hn hX he
  rcases cross_or_four hd hX hn he with hcross | ⟨c,hc⟩
  · exact Or.inl hcross
  · exact h d X hn hX c hc

/-- The three-pair case gives the exceptional set. A critical triple
would contradict the equations for the outside simplex. -/
theorem four_edge_classification : FourEdgeClassification := by
  intro d X hn hX c h
  have H := h.data hX
  rcases four_edge_sizes H.sphere H.count H.edges with hp | ⟨C,hc,hn',hp⟩
  · exact Or.inr (three_pair_case H hp hn (slice_subset X c) sdiff_subset)
  · exact (no_path H hc hn' hp).elim

/-- Theorem `th:contain`. -/
theorem containment : Containment :=
  containment_of_four four_edge_classification

#print axioms four_edge_classification
#print axioms containment
end ContactProofs.PaperA
