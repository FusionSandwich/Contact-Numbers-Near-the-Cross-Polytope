/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Blocks
import ContactProofs.PaperA.Eigenvalues

/-! # Spectral meaning of the three kinds of components -/

open Classical Matrix Finset
noncomputable section
namespace ContactProofs.PaperA

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Matrix ι ι ℝ}

/-- The principal matrix on a set of vertices. -/
abbrev principal (W : Matrix ι ι ℝ) (C : Finset ι) :=
  W.submatrix (fun i : C => i.val) (fun i : C => i.val)

theorem principal_hermitian (hs : W.IsHermitian) (C : Finset ι) :
    (principal W C).IsHermitian := hs.submatrix _

variable {C : Finset ι}

private lemma sum_supported {f : ι → ℝ} (h : Supported C f) :
    (∑ i : C, f i.val) = ∑ i, f i := by
  exact (Finset.sum_subtype C (p := fun i => i ∈ C) (fun _ => Iff.rfl) f).symm.trans
    (sum_subset (subset_univ C) fun i _ hi => h i hi)

theorem principal_energy (W : Matrix ι ι ℝ) {u : ι → ℝ} (hu : Supported C u) :
    energy (principal W C) (fun i : C => u i.val) = energy W u := by
  have hm (i : C) :
      ((1 - principal W C) *ᵥ (fun j : C => u j.val)) i = ((1 - W) *ᵥ u) i.val := by
    rw [sub_mulVec, one_mulVec, sub_mulVec, one_mulVec, Pi.sub_apply, Pi.sub_apply]
    have hh : Supported C (fun j => W i.val j * u j) := by
      intro j hj
      simp [hu j hj]
    exact congrArg (u i.val - ·) (sum_supported hh)
  have hh : Supported C (fun i => u i * ((1 - W) *ᵥ u) i) := by
    intro i hi
    simp [hu i hi]
  simp only [energy, dotProduct, hm]
  exact sum_supported hh

private lemma extend_vector (v : C → ℝ) :
    ∃ u : ι → ℝ, Supported C u ∧ (fun i : C => u i.val) = v := by
  refine ⟨fun i => if hi : i ∈ C then v ⟨i, hi⟩ else 0, ?_, ?_⟩
  · intro i hi
    exact dif_neg hi
  · funext i
    simp [i.property]

private lemma restrict_ne_zero {u : ι → ℝ} (hu : Supported C u) (hn : u ≠ 0) :
    (fun i : C => u i.val) ≠ 0 := by
  intro he
  apply hn
  funext i
  by_cases hi : i ∈ C
  · exact congrFun he ⟨i, hi⟩
  · exact hu i hi

theorem no_supercritical_iff (hs : W.IsHermitian) (C : Finset ι) :
    ¬ Supercritical W C ↔ ∀ i, (principal_hermitian hs C).eigenvalues i ≤ 1 := by
  rw [← shift_psd_iff]
  constructor
  · intro h
    apply psd_of_energy (principal_hermitian hs C)
    intro v
    obtain ⟨u, hu, rfl⟩ := extend_vector v
    rw [principal_energy W hu]
    exact le_of_not_gt fun hn => h ⟨u, hu, hn⟩
  · rintro hp ⟨u, hu, hn⟩
    rw [← principal_energy W hu] at hn
    exact (energy_nonneg hp _).not_gt hn

/-- Supercritical means that the principal matrix has an eigenvalue above one. -/
theorem supercritical_iff (hs : W.IsHermitian) (C : Finset ι) :
    Supercritical W C ↔ ∃ i, 1 < (principal_hermitian hs C).eigenvalues i := by
  rw [← not_iff_not, no_supercritical_iff hs C]
  simp

/-- Subcritical means that every eigenvalue of the principal matrix is below one. -/
theorem subcritical_iff (hs : W.IsHermitian) (C : Finset ι) :
    Subcritical W C ↔ ∀ i, (principal_hermitian hs C).eigenvalues i < 1 := by
  rw [← shift_pd_iff]
  constructor
  · intro h
    refine PosDef.of_dotProduct_mulVec_pos
      (isHermitian_one.sub (principal_hermitian hs C)) ?_
    intro v hv
    obtain ⟨u, hu, rfl⟩ := extend_vector v
    have hn : u ≠ 0 := by
      intro he
      apply hv
      funext i
      exact congrFun he i.val
    have he := h u hu hn
    rw [← principal_energy W hu] at he
    simpa [energy] using he
  · intro hp u hu hn
    rw [← principal_energy W hu]
    simpa [energy] using hp.dotProduct_mulVec_pos (restrict_ne_zero hu hn)

/-- Critical means that the largest eigenvalue of the principal matrix is one. -/
theorem critical_iff (hs : W.IsHermitian) (C : Finset ι) :
    Critical W C ↔ (∀ i, (principal_hermitian hs C).eigenvalues i ≤ 1) ∧
      ∃ i, (principal_hermitian hs C).eigenvalues i = 1 := by
  rw [Critical, no_supercritical_iff hs C, subcritical_iff hs C]
  constructor
  · rintro ⟨h, hn⟩
    simp only [not_forall, not_lt] at hn
    obtain ⟨i, hi⟩ := hn
    exact ⟨h, i, (h i).antisymm hi⟩
  · rintro ⟨h, i, hi⟩
    exact ⟨h, fun hn => (hn i).ne hi⟩

#print axioms supercritical_iff
#print axioms subcritical_iff
#print axioms critical_iff

end ContactProofs.PaperA
