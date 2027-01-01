/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Statements

/-! # The orthonormal basis for the exceptional set -/

open scoped RealInnerProductSpace
namespace ContactProofs.PaperA

set_option maxHeartbeats 800000 in
theorem exceptional_basis (a b c p r : E 5)
    (ha : ⟪a,a⟫ = 1) (hb : ⟪b,b⟫ = 1) (hc : ⟪c,c⟫ = 1) (hp : ⟪p,p⟫ = 1)
    (hab : ⟪a,b⟫ = 0) (hac : ⟪a,c⟫ = 0) (hbc : ⟪b,c⟫ = 0)
    (hap : ⟪a,p⟫ = 0) (hbp : ⟪b,p⟫ = 0) (hcp : ⟪c,p⟫ = 0)
    (hra : ⟪r,a⟫ = 0) (hrb : ⟪r,b⟫ = 0) (hrc : ⟪r,c⟫ = 0)
    (hrp : ⟪r,p⟫ = 1) (hr : ‖r‖^2 = 5) :
    Orthonormal ℝ ![a,b,c,p,(1/2 : ℝ) • (r-p)] := by
  let q := (1/2 : ℝ) • (r-p)
  have hrr := (real_inner_self_eq_norm_sq r).trans hr
  have hqa : ⟪q,a⟫ = 0 := by simp [q,real_inner_smul_left,inner_sub_left,hra,real_inner_comm a p,hap]
  have hqb : ⟪q,b⟫ = 0 := by simp [q,real_inner_smul_left,inner_sub_left,hrb,real_inner_comm b p,hbp]
  have hqc : ⟪q,c⟫ = 0 := by simp [q,real_inner_smul_left,inner_sub_left,hrc,real_inner_comm c p,hcp]
  have hqp : ⟪q,p⟫ = 0 := by
    dsimp only [q]
    rw [real_inner_smul_left,inner_sub_left,hrp,hp,sub_self,mul_zero]
  have hqq : ⟪q,q⟫ = 1 := by
    dsimp only [q]
    rw [real_inner_smul_left,real_inner_smul_right,inner_sub_left,inner_sub_right,
      inner_sub_right,hrr,hrp,real_inner_comm r p,hrp,hp]
    norm_num
  have unit {v : E 5} (hv : ⟪v,v⟫ = 1) : ‖v‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at hv
    nlinarith [norm_nonneg v]
  change Orthonormal ℝ ![a,b,c,p,q]
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [unit ha,unit hb,unit hc,unit hp,unit hqq,ha,hb,hc,hp,hqq,hab,hac,hbc,hap,hbp,hcp,hqa,hqb,hqc,hqp,
      (real_inner_comm a b).trans hab,(real_inner_comm a c).trans hac,
      (real_inner_comm b c).trans hbc,(real_inner_comm a p).trans hap,
      (real_inner_comm b p).trans hbp,(real_inner_comm c p).trans hcp,
      (real_inner_comm q a).trans hqa,(real_inner_comm q b).trans hqb,
      (real_inner_comm q c).trans hqc,(real_inner_comm q p).trans hqp]

#print axioms exceptional_basis
end ContactProofs.PaperA
