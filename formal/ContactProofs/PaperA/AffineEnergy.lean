/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Distance

/-! # Affine independence from the shifted form -/

open Classical Finset Matrix
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {W : Finset (E d)}

theorem affine_of_energy (h : ∀ u : W → ℝ, u ≠ 0 → 0 < energy (N W) u) :
    AffineIndependent ℝ (fun i : W => i.val) := by
  rw [affineIndependent_iff_of_fintype]
  intro u hu hm i
  rw [univ.weightedVSub_eq_linear_combination hu] at hm
  have he := form W u hu
  rw [hm, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] at he
  have hz : u = 0 := by
    by_contra hn
    exact (h u hn).ne' he
  rw [hz, Pi.zero_apply]

/-- A simplex has identity shifted matrix. -/
theorem simplex_affine (hw : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → dist x y = 1) :
    AffineIndependent ℝ (fun i : W => i.val) := by
  have hz : N W = 0 := by
    ext i j
    by_cases h : i = j
    · subst j
      simp
    · simp [N,h,hw _ i.property _ j.property (Subtype.val_injective.ne h)]
  apply affine_of_energy
  intro u hu
  rw [energy, hz, sub_zero, one_mulVec, dotProduct]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  exact sum_pos' (fun i _ => mul_self_nonneg _) ⟨i,mem_univ i, mul_self_pos.mpr hi⟩

#print axioms affine_of_energy
#print axioms simplex_affine
end ContactProofs.PaperA
