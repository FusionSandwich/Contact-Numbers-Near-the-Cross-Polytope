/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.SphereLemma
import ContactProofs.PaperA.Width
import ContactProofs.PaperA.Basic

/-! # Reducing Theorem `th:contain` to the sections with four edges -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {X Z : Finset (E d)} {c : E d}

/-- The sizes of the three critical components in a four-edge section. -/
theorem four_edge_sizes (hc : OnSphere Z c) (ha : (criticalParts (N Z)).card = 3)
    (he : noncontacts Z = 4) :
    (∀ C ∈ criticalParts (N Z), C.card = 2) ∨
    (∃ C ∈ criticalParts (N Z), C.card = 3 ∧
      ∀ D ∈ criticalParts (N Z), D ≠ C → D.card = 2) := by
  let A := criticalParts (N Z)
  have hi : (∑ C ∈ A, (C.card - 1)) ≤ 4 :=
    (component_budget (X := Z) (A := A) (filter_subset _ _)).trans_eq he
  by_cases hp : ∀ C ∈ A, C.card = 2
  · exact Or.inl hp
  push Not at hp
  obtain ⟨C,hC,hne⟩ := hp
  have hh := hc.two_le hC
  have hn : (A.erase C).card = 2 := by
    rw [card_erase_of_mem hC]
    change A.card = 3 at ha
    omega
  have hlo : ∀ D ∈ A.erase C, 1 ≤ D.card - 1 := by
    intro D hD
    have := hc.two_le (mem_of_mem_erase hD)
    omega
  have hsum := sum_le_sum hlo
  have hs : (∑ _D ∈ A.erase C, (1 : ℕ)) = 2 := by simp [hn]
  rw [← add_sum_erase A (fun D => D.card - 1) hC] at hi
  have heq : (∑ _D ∈ A.erase C, (1 : ℕ)) = ∑ D ∈ A.erase C, (D.card - 1) := by omega
  refine Or.inr ⟨C,hC,by omega,?_⟩
  intro D hD hdc
  have hk := (sum_eq_sum_iff_of_le hlo).mp heq D (mem_erase.mpr ⟨hdc,hD⟩)
  omega

/-- All remaining data before the last two subcases of the containment proof. -/
def FourEdges (X : Finset (E d)) (c : E d) : Prop :=
  let Z := sphereSlice X c
  let O := X \ Z
  (d = 5 ∨ d = 6) ∧ Z.card = d + 3 ∧ (criticalParts (N Z)).card = 3 ∧
    noncontacts Z = 4 ∧ noncontacts X = 3 * d + 1 ∧
    O.card = d - 1 ∧ AllTouch O ∧ (∀ x ∈ O, misses Z x = 3)

/-- Equality in the budget forces every outside vertex to have minimum
cost, and there are no edges between them. -/
theorem ResidualSphere.four_edges (h : ResidualSphere X c) (hd : 5 ≤ d)
    (hX : Separated X) (hn : X.card = 2 * d + 2) (he : noncontacts X ≤ 3 * d + 1) :
    FourEdges X c := by
  obtain ⟨hu,hz,ha,hi,ht⟩ := h.reduce (by omega) hX hn he
  let Z := sphereSlice X c
  change Z.card = d + 3 at hz
  change (criticalParts (N Z)).card = 3 at ha
  change noncontacts Z = 4 at hi
  have hs : Z ⊆ X := slice_subset X c
  have hc : OnSphere Z c := slice_sphere X c
  have hm (x : E d) (hx : x ∈ X) (hx' : x ∉ Z) : 3 ≤ misses Z x := by
    rw [← ha]
    exact hc.misses_le (separated_subset hX hs) (fun hh => hx' (mem_filter.mpr ⟨hx,hh⟩))
  obtain ⟨T,hT,hall,hcost,hcard⟩ := outside_survivors hs 3 hm
  have hsize := card_sdiff_of_subset hs
  have heq : T = X \ Z := eq_of_subset_of_card_le hT (by omega)
  rw [heq] at hall hcost
  exact ⟨by omega, hz,ha,hi,ht,show (X \ Z).card = d - 1 by omega,hall,hcost⟩

theorem cross_or_four (hd : 5 ≤ d) (hX : Separated X) (hn : X.card = 2 * d + 2)
    (he : noncontacts X ≤ 3 * d + 1) : ContainsCross X ∨ ∃ c, FourEdges X c := by
  obtain ⟨C,hc,hs⟩ := exists_supercritical X hX (by omega) (by omega)
  have hU : HeavyPart X (partPoints C) := ⟨C,hc,hs,rfl⟩
  rcases cases_of_width hd hX hn he hU (hU.width hX hd hn he) with h | ⟨c,h⟩
  · exact Or.inl h
  · exact Or.inr ⟨c,h.four_edges hd hX hn he⟩

/-- Containment at the tighter noncontact allowance for every d ≥ 5. -/
theorem contain_tight (hd : 5 ≤ d) (hX : Separated X) (hn : X.card = 2*d + 2)
    (he : noncontacts X ≤ 3*d) : ContainsCross X := by
  rcases cross_or_four hd hX hn (by omega) with h | ⟨c,h⟩
  · exact h
  · have ht : noncontacts X = 3*d + 1 := h.2.2.2.2.1
    omega

/-- Full allowance in Theorem `th:contain` for all d ≥ 7. -/
theorem contain_large (hd : 7 ≤ d) (hX : Separated X) (hn : X.card = 2*d + 2)
    (he : noncontacts X ≤ 3*d + 1) : ContainsCross X := by
  rcases cross_or_four (by omega) hX hn he with h | ⟨c,h⟩
  · exact h
  · have ht : d = 5 ∨ d = 6 := h.1
    omega

#print axioms four_edge_sizes
#print axioms cross_or_four
#print axioms contain_tight
#print axioms contain_large
end ContactProofs.PaperA
