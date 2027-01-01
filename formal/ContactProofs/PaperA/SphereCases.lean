/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Extract
import ContactProofs.PaperA.Deletion
import ContactProofs.PaperA.BudgetCases

/-! # Reducing containment to the two residual sphere cases -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {X Y Z U : Finset (E d)} {c : E d}

/-- Record the remaining possibilities with the actual full sphere section.
The first alternative spends the entire budget on four critical pairs.
In the second alternative only one noncontact may be left over. -/
def ResidualSphere (X : Finset (E d)) (c : E d) : Prop :=
  let Z := sphereSlice X c
  let a := (criticalParts (N Z)).card
  (d = 5 ∧ Z.card = 9 ∧ a = 4 ∧ noncontacts Z = 4 ∧ noncontacts X = 16) ∨
    (Z.card = d + 3 ∧ a = 3 ∧ 3 ≤ noncontacts Z ∧ noncontacts Z ≤ 4 ∧
      noncontacts Z + (d - 1) * 3 ≤ noncontacts X)

/-- The budget argument also applies to Lemma `lem:sphere` in dimension four. -/
theorem sphere_cases (hd : 4 ≤ d) (hX : Separated X) (hn : X.card = 2 * d + 2)
    (he : noncontacts X ≤ 3 * d + 1) (hy : d + 3 ≤ (sphereSlice X c).card) :
    ContainsCross X ∨ ResidualSphere X c := by
  let Z := sphereSlice X c
  let A := criticalParts (N Z)
  have hz : Z ⊆ X := slice_subset X c
  have hc : OnSphere Z c := slice_sphere X c
  have hZ := separated_subset hX hz
  have hu := hc.size_le hZ
  have ha : Z.card - d ≤ A.card := (hc.critical_bounds hZ).1
  change d + 3 ≤ Z.card at hy
  have hi : A.card ≤ noncontacts Z :=
    hc.critical_cost.trans (component_budget (X := Z) (filter_subset _ _))
  have ho : noncontacts Z + (X.card - Z.card) * A.card ≤ noncontacts X := by
    refine outside_budget hz fun x hx h => hc.misses_le hZ ?_
    exact fun hh => h (mem_filter.mpr ⟨hx, hh⟩)
  have hb : (X.card - Z.card + 1) * A.card ≤ noncontacts X := sphere_budget_simple hX c
  rcases budget_cases hd (by omega) (by omega) (by omega) hb he with h | h | h
  · exact Or.inl ((containsCross_iff X).mpr ⟨Z, hz, hc.full_cross hZ (by omega)⟩)
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := h
    rw [h₂, h₃] at ho
    right
    change (d = 5 ∧ Z.card = 9 ∧ A.card = 4 ∧ noncontacts Z = 4 ∧ noncontacts X = 16) ∨ _
    exact Or.inl ⟨h₁, by omega, h₃, by omega, h₄⟩
  · obtain ⟨h₁,h₂⟩ := h
    rw [h₂, show X.card - Z.card = d - 1 by omega] at ho
    right
    change _ ∨ (Z.card = d + 3 ∧ A.card = 3 ∧ 3 ≤ noncontacts Z ∧ noncontacts Z ≤ 4 ∧
      noncontacts Z + (d - 1) * 3 ≤ noncontacts X)
    exact Or.inr ⟨by omega, h₂, by omega, by omega, ho⟩

/-- The tighter bound in Lemma `lem:sphere` excludes the interior case
and forces three noncontacts on the section in the remaining case. -/
theorem tight_sphere_cases (hd : 4 ≤ d) (hX : Separated X) (hn : X.card = 2 * d + 2)
    (he : noncontacts X ≤ 3 * d) (hy : d + 3 ≤ (sphereSlice X c).card) :
    ContainsCross X ∨
      ((sphereSlice X c).card = d + 3 ∧ (criticalParts (N (sphereSlice X c))).card = 3 ∧
        noncontacts (sphereSlice X c) = 3 ∧ noncontacts X = 3 * d) := by
  rcases sphere_cases hd hX hn (by omega) hy with h | h
  · exact Or.inl h
  unfold ResidualSphere at h
  try dsimp only at h
  rcases h with ⟨h₁,_,_,_,h₂⟩ | ⟨h₁,h₂,h₃,h₄,h₅⟩
  · omega
  · exact Or.inr ⟨h₁, h₂, by omega, by omega⟩

/-- The cycle count and Lemma `lem:extract` together, given the width bound. -/
theorem cases_of_width (hd : 5 ≤ d) (hX : Separated X) (hn : X.card = 2 * d + 2)
    (he : noncontacts X ≤ 3 * d + 1) (hU : HeavyPart X U) (hu : d + 5 ≤ U.card) :
    ContainsCross X ∨ ∃ c, ResidualSphere X c := by
  obtain ⟨Y,hy,hsize,h⟩ := deletion_endpoint hd hX hn he hU hu
  obtain ⟨c,hc⟩ := extract_center hX hy (by omega) h
  exact (sphere_cases (by omega) hX hn he (hsize.trans (card_le_card hc))).imp_right
    (fun h => ⟨c,h⟩)

#print axioms sphere_cases
#print axioms tight_sphere_cases
#print axioms cases_of_width

end ContactProofs.PaperA
