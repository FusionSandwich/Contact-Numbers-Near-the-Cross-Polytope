/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.PairProduct

/-! # Transfer of nullity under block congruence -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA.Pairing

open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
variable (P : Pairing A)

def D : Matrix ι ι ℝ := (1-P.A₀) * P.C

theorem right_inverse (x : ι → ℝ) : P.C *ᵥ (P.D *ᵥ x) = x := by
  rw [D,← mulVec_mulVec]
  exact P.inverse_vec x

theorem kernel_map {x : ι → ℝ} (h : (1-A) *ᵥ x = 0) :
    (1-P.T) *ᵥ (P.D *ᵥ x) = 0 := by
  rw [P.T_shift,← mulVec_mulVec,P.right_inverse,← mulVec_mulVec,h,mulVec_zero]

/-- The nullity inequality used in equation (many-deficit). -/
theorem nullity_le :
    Module.finrank ℝ (1-A).mulVecLin.ker ≤ Module.finrank ℝ (1-P.T).mulVecLin.ker := by
  let U := (1-A).mulVecLin.ker
  let V := (1-P.T).mulVecLin.ker
  let f : U →ₗ[ℝ] V :=
    { toFun := fun x => ⟨P.D *ᵥ x.val,LinearMap.mem_ker.mpr
        (P.kernel_map (LinearMap.mem_ker.mp x.property))⟩
      map_add' := by
        intro x y
        exact Subtype.ext (mulVec_add P.D x.val y.val)
      map_smul' := by
        intro a x
        apply Subtype.ext
        change P.D *ᵥ (a • x.val) = a • (P.D *ᵥ x.val)
        rw [mulVec_smul] }
  have hf : Function.Injective f := by
    intro x y he
    have h : P.D *ᵥ x.val = P.D *ᵥ y.val := congrArg Subtype.val he
    exact Subtype.ext ((P.right_inverse x.val).symm.trans
      ((congrArg (fun u => P.C *ᵥ u) h).trans (P.right_inverse y.val)))
  exact LinearMap.finrank_le_finrank_of_injective hf

#print axioms nullity_le

end ContactProofs.PaperA.Pairing
