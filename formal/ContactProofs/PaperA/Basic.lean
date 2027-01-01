/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Definitions
import ContactProofs.PaperA.Sphere
import ContactProofs.PaperA.Principal
import ContactProofs.PaperA.Nullity

/-! # Lemma `lem:spectrum`

The index type of the matrix is the set of points itself. Eigenvalues are
indexed by the orthonormal eigenbasis, so both counts include multiplicity.
The principal-matrix interpretations of the component predicates are
`supercritical_iff`, `critical_iff` and `subcritical_iff`. -/

open Classical Matrix Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} (X : Finset (E d))

/-- Lemma `lem:spectrum`, at most one eigenvalue above one. -/
theorem above_one :
    (univ.filter fun i => 1 < (N_hermitian X).eigenvalues i).card ≤ 1 :=
  (centered X).at_most_one (N_hermitian X)

/-- Lemma `lem:spectrum`, at least `n-d-2` eigenvalues equal to one. -/
theorem at_one :
    X.card - d - 2 ≤ (univ.filter fun i => (N_hermitian X).eigenvalues i = 1).card := by
  rw [← multiplicity_one (N_hermitian X)]
  exact nullity X

/-- Lemma `lem:spectrum`, the supercritical alternative. -/
theorem supercritical_case (hX : Separated X) {C : Finset X}
    (hC : C ∈ components (N X)) (hs : Supercritical (N X) C) :
    (∀ D ∈ components (N X), D ≠ C → Subcritical (N X) D) ∧
    (∀ u : X → ℝ, (1 - N X) *ᵥ u = 0 →
      (∑ i, u i) = 0 ∧ ∑ i, u i • i.val = 0) := by
  refine ⟨fun _ hD hne => hs.others (N_hermitian X) (N_nonneg X hX) (centered X) hC hD hne, ?_⟩
  obtain ⟨v, _, hv⟩ := hs
  exact kernel_dependence X hv

/-- On any critical sphere the number of critical components lies between
`n-d` and `n/2`. -/
theorem sphere_counts (hX : Separated X) {c : E d} (hc : OnSphere X c) :
    X.card - d ≤ (criticalParts (N X)).card ∧
    2 * (criticalParts (N X)).card ≤ X.card := by
  constructor
  · exact hc.nullity.trans_eq
      (nullity_eq_critical (N_hermitian X) (N_nonneg X hX) hc.psd)
  · simpa only [Fintype.card_coe] using twice_critical_le (N_diag X) hc.psd

/-- Lemma `lem:spectrum`, the semidefinite alternative. -/
theorem no_supercritical_case (hX : Separated X) (hn : d + 2 ≤ X.card)
    (h : ∀ C ∈ components (N X), ¬ Supercritical (N X) C) :
    (∃ c : E d, ∀ x ∈ X, dist x c = 1 / Real.sqrt 2) ∧
    X.card - d ≤ (criticalParts (N X)).card ∧
    2 * (criticalParts (N X)).card ≤ X.card := by
  have hp := (psd_iff_no_supercritical (N_hermitian X) (N_nonneg X hX)).mpr h
  obtain ⟨c, hc⟩ := common_sphere X hX hn hp
  exact ⟨⟨c, (onSphere_iff X c).mp hc⟩, sphere_counts X hX hc⟩

/-- Lemma `lem:spectrum`, last assertion, in positive dimension.
In dimension zero a singleton has no supercritical component. -/
theorem exists_supercritical (hX : Separated X) (hd : 1 ≤ d) (hn : 2 * d < X.card) :
    ∃ C ∈ components (N X), Supercritical (N X) C := by
  by_contra! h
  obtain ⟨_, hlo, hhi⟩ := no_supercritical_case X hX (by omega) h
  omega

/-- The assertions of Lemma `lem:spectrum` for a given configuration. -/
def Spectrum : Prop :=
  (univ.filter fun i => 1 < (N_hermitian X).eigenvalues i).card ≤ 1 ∧
  X.card - d - 2 ≤ (univ.filter fun i => (N_hermitian X).eigenvalues i = 1).card ∧
  (∀ C ∈ components (N X), Supercritical (N X) C →
    (∀ D ∈ components (N X), D ≠ C → Subcritical (N X) D) ∧
    (∀ u : X → ℝ, (1 - N X) *ᵥ u = 0 →
      (∑ i, u i) = 0 ∧ ∑ i, u i • i.val = 0)) ∧
  (d + 2 ≤ X.card → (∀ C ∈ components (N X), ¬ Supercritical (N X) C) →
    (∃ c : E d, ∀ x ∈ X, dist x c = 1 / Real.sqrt 2) ∧
    X.card - d ≤ (criticalParts (N X)).card ∧
    2 * (criticalParts (N X)).card ≤ X.card) ∧
  (1 ≤ d → 2 * d < X.card → ∃ C ∈ components (N X), Supercritical (N X) C)

/-- Lemma `lem:spectrum`. -/
theorem spectrum (hX : Separated X) : Spectrum X :=
  ⟨above_one X, at_one X, fun _ => supercritical_case X hX,
    no_supercritical_case X hX, exists_supercritical X hX⟩

/-- Closed statement of Lemma `lem:spectrum` for the library's theorem list. -/
def SpectrumLemma : Prop := ∀ d : ℕ, ∀ X : Finset (E d), Separated X → Spectrum X

theorem spectrum_lemma : SpectrumLemma := fun _ X => spectrum X

#print axioms spectrum_lemma
#print axioms above_one
#print axioms at_one
#print axioms supercritical_case
#print axioms no_supercritical_case
#print axioms exists_supercritical
#print axioms spectrum

end ContactProofs.PaperA
