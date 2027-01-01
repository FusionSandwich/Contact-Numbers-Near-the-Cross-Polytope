/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Blocks

/-! # The alternatives for components in Lemma `lem:spectrum` -/

open Classical Matrix Finset
noncomputable section
namespace ContactProofs.PaperA

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Matrix ι ι ℝ}
variable {C D : Finset ι}

/-- Orthogonality of vectors on different components for the shifted form. -/
lemma other_block_zero (hw : ∀ i j, 0 ≤ W i j)
    (hC : C ∈ components W) (hD : D ∈ components W) (hne : C ≠ D)
    {v u : ι → ℝ} (hv : Supported C v) (hu : Supported D u) :
    v ⬝ᵥ ((1 - W) *ᵥ u) = 0 := by
  have hd := disjoint_left.mp (components_disjoint hC hD hne)
  have ht := hu.shift hw hD
  apply sum_eq_zero
  intro i _
  by_cases hi : i ∈ C
  · exact mul_eq_zero_of_right _ (ht i (hd hi))
  · exact mul_eq_zero_of_left (hv i hi) _

/-- Lemma `lem:spectrum`. In the presence of a supercritical component,
even a zero-energy vector on a different component is impossible.
Taking its absolute value gives a nonzero sum. -/
theorem Supercritical.others (hs : W.IsHermitian) (hw : ∀ i j, 0 ≤ W i j)
    (hc : CenteredPSD W) (hC : C ∈ components W) (hbig : Supercritical W C)
    (hD : D ∈ components W) (hne : D ≠ C) : Subcritical W D := by
  obtain ⟨v, hv, hvneg⟩ := hbig
  intro u hu hne0
  by_contra! hle
  have ha : Supported D (fun i => |u i|) := by
    intro i hi
    simp [hu i hi]
  have hz := hc.sum_eq_zero hs hvneg ((energy_abs_le hw u).trans hle)
    (other_block_zero hw hC hD hne.symm hv ha)
  exact (abs_sum_pos hne0).ne' hz

lemma Subcritical.not_supercritical (h : Subcritical W C) : ¬ Supercritical W C := by
  rintro ⟨u, hu, hneg⟩
  have hne : u ≠ 0 := by
    rintro rfl
    simp [energy] at hneg
  exact (h u hu hne).not_ge hneg.le

/-- Sum the form over the components. -/
theorem sum_component_energy (hw : ∀ i j, 0 ≤ W i j) (u : ι → ℝ) :
    ∑ C ∈ components W, energy W (cut C u) = energy W u := by
  calc
    _ = ∑ C ∈ components W, ∑ i, cut C u i * cut C ((1 - W) *ᵥ u) i := by
      apply sum_congr rfl
      intro C hC
      rw [energy, cut_shift hw hC, dotProduct]
    _ = energy W u := by
      rw [sum_comm, energy, dotProduct]
      apply sum_congr rfl
      intro i _
      rw [sum_eq_single_of_mem (piece W i) (piece_mem W i)]
      · simp only [cut, ite_eq_left (self_mem_piece W i)]
      · intro C hC hne
        have hn : i ∉ C := fun hi => hne (piece_eq hC hi).symm
        simp [cut, hn]

/-- The shifted matrix is positive semidefinite precisely when there
is no supercritical component. -/
theorem psd_iff_no_supercritical (hs : W.IsHermitian) (hw : ∀ i j, 0 ≤ W i j) :
    (1 - W).PosSemidef ↔ ∀ C ∈ components W, ¬ Supercritical W C := by
  constructor
  · rintro hp _ _ ⟨u, _, hu⟩
    exact (energy_nonneg hp u).not_gt hu
  · intro h
    refine psd_of_energy hs fun u => ?_
    rw [← sum_component_energy hw]
    exact sum_nonneg fun C hC => le_of_not_gt fun hn => h C hC ⟨_, cut_supported C u, hn⟩

/-- A critical component of a semidefinite matrix carries a null vector. -/
lemma Critical.exists_kernel (hp : (1 - W).PosSemidef) (h : Critical W C) :
    ∃ u : ι → ℝ, Supported C u ∧ u ≠ 0 ∧ (1 - W) *ᵥ u = 0 := by
  by_contra hn
  apply h.2
  intro u hu hne
  exact lt_of_le_of_ne (energy_nonneg hp u) fun he =>
    hn ⟨u, hu, hne, (energy_zero_iff hp).mp he.symm⟩

/-- A supported nonzero null vector singles out a critical component. -/
lemma critical_of_kernel (hp : (1 - W).PosSemidef)
    {u : ι → ℝ} (hu : Supported C u) (hne : u ≠ 0) (hk : (1 - W) *ᵥ u = 0) :
    Critical W C := by
  constructor
  · rintro ⟨v, _, hneg⟩
    exact (energy_nonneg hp v).not_gt hneg
  · exact fun h => (h u hu hne).ne' ((energy_zero_iff hp).mpr hk)

#print axioms Supercritical.others
#print axioms psd_iff_no_supercritical

end ContactProofs.PaperA
