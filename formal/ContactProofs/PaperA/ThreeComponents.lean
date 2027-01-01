/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.CriticalCenter

/-! # Component facts for the three-outsider argument -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

open Matrix

/-- The critical vertex set can be a component of any induced
configuration. Its kernel is expressed in ambient coordinates with
zero extension. The squared radius is in the shared unit convention. -/
def ThreeComponents : Prop :=
  ∀ d : ℕ, ∀ Z : Finset (E d), Separated Z →
  (∀ C ∈ components (N Z), Supercritical (N Z) C →
    ∀ D ∈ components (N Z), D ≠ C → Subcritical (N Z) D) ∧
  (∀ C ∈ criticalParts (N Z),
    (∃ u : Z → ℝ, Supported C u ∧ (∀ i ∈ C, 0 < u i) ∧ (1-N Z) *ᵥ u = 0 ∧
      ∀ v : Z → ℝ, Supported C v → (1-N Z) *ᵥ v = 0 → ∃ a : ℝ, v = a • u) ∧
    (∃ c, OnSphere Z c ∧ ∀ x : E d, (∀ i ∈ C, 1 ≤ dist x i.val) →
      1/2 ≤ dist x c ^ 2 ∧ (dist x c ^ 2 = 1/2 ↔ ∀ i ∈ C, dist x i.val = 1))) ∧
  (d+2 ≤ Z.card → (∀ C ∈ components (N Z), ¬ Supercritical (N Z) C) →
      Z.card-d ≤ (criticalParts (N Z)).card)

theorem three_components : ThreeComponents := by
  intro d Z hZ
  exact ⟨fun _ hc hh => (supercritical_case Z hZ hc hh).1,
    fun _ hc => ⟨critical_generator hZ hc,critical_center hZ hc⟩,
    fun hn h => (no_supercritical_case Z hZ hn h).2.1⟩

#print axioms three_components

end ContactProofs.PaperA
