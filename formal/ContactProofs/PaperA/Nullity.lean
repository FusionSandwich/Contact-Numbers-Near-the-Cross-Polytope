/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Critical

/-! # Nullity and critical components in the semidefinite case -/

open Classical Matrix Finset
noncomputable section
namespace ContactProofs.PaperA

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Matrix ι ι ℝ}

/-- In the semidefinite case of Lemma `lem:spectrum`, the positive vectors
on the critical components provide one independent direction apiece. -/
theorem nullity_eq_critical (hs : W.IsHermitian) (hw : ∀ i j, 0 ≤ W i j)
    (hp : (1 - W).PosSemidef) :
    Module.finrank ℝ (1 - W).mulVecLin.ker = (criticalParts W).card := by
  refine (nullity_le_critical hs hw hp).antisymm ?_
  let K := (1 - W).mulVecLin.ker
  have hcomp (B : criticalParts W) : B.val ∈ components W :=
    (mem_filter.mp B.property).1
  have hex (B : criticalParts W) :
      ∃ v : K, Supported B.val v.val ∧ ∀ j ∈ B.val, 0 < v.val j := by
    have hcrit : Critical W B.val := (mem_filter.mp B.property).2
    obtain ⟨u, hu, hpos, hk⟩ := hcrit.positive hs hw hp (hcomp B)
    exact ⟨⟨u, LinearMap.mem_ker.mpr hk⟩, hu, hpos⟩
  choose v hv using hex
  have hind : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro a ha B
    obtain ⟨i, hi⟩ := component_nonempty (hcomp B)
    let ev : K →ₗ[ℝ] ℝ :=
      { toFun := fun x => x.val i
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    have he := congrArg ev ha
    rw [map_sum, map_zero, sum_eq_single_of_mem B (mem_univ B)] at he
    · rw [map_smul, smul_eq_mul] at he
      exact (mul_eq_zero.mp he).resolve_right ((hv B).2 i hi).ne'
    · intro C _ hne
      have hd := components_disjoint (hcomp B) (hcomp C) (Subtype.val_injective.ne hne.symm)
      have hz : ev (v C) = 0 := (hv C).1 i (disjoint_left.mp hd hi)
      rw [map_smul, hz, smul_zero]
  have h := hind.fintype_card_le_finrank
  rw [Fintype.card_coe] at h
  exact h

#print axioms nullity_eq_critical

end ContactProofs.PaperA
