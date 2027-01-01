/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Nullity
import ContactProofs.PaperA.AntipodalPairs

/-! # Full rank of the spherical section in the last cases of containment -/

open Classical Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {Z : Finset (E d)} {c : E d}

/-- Unit vector of a spherical point in the rescaled coordinates. -/
def radial (c : E d) (i : Z) := Real.sqrt 2 • (i.val - c)

theorem OnSphere.radial_inner (hc : OnSphere Z c) (i j : Z) :
    ⟪radial c i, radial c j⟫ = 1 - dist i.val j.val ^ 2 := by
  rw [radial, radial, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq,
    Real.sq_sqrt (by norm_num), ← hc.gram, shift_entry]

theorem OnSphere.radial_unit (hc : OnSphere Z c) (i : Z) :
    ⟪radial c i, radial c i⟫ = 1 := by rw [hc.radial_inner,dist_self]; norm_num

theorem OnSphere.radial_orth (hc : OnSphere Z c) (hZ : Separated Z)
    {C : Finset Z} (hC : C ∈ components (N Z)) {i j : Z} (hi : i ∈ C) (hj : j ∉ C) :
    ⟪radial c i,radial c j⟫ = 0 := by
  rw [hc.radial_inner, between_parts hZ hC hi hj, one_pow, sub_self]

/-- Equality in the dimension estimate implies that the radial vectors
span the ambient space. Thus their inner products determine a vector. -/
theorem OnSphere.determine (hc : OnSphere Z c) (hZ : Separated Z)
    (hn : Z.card = d + (criticalParts (N Z)).card)
    {u v : E d} (h : ∀ i : Z, ⟪u,radial c i⟫ = ⟪v,radial c i⟫) : u = v := by
  let f := weighted (fun i : Z => i.val - c)
  have hk : f.ker ≤ (1 - N Z).mulVecLin.ker := by
    intro w hw
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    have hz : weighted (fun i : Z => i.val - c) w = 0 := LinearMap.mem_ker.mp hw
    funext i
    rw [hc.mulVec, hz, inner_zero_right, mul_zero, Pi.zero_apply]
  have hm := Submodule.finrank_mono hk
  rw [nullity_eq_critical (N_hermitian Z) (N_nonneg Z hZ) hc.psd] at hm
  have hr := f.finrank_range_add_finrank_ker
  rw [Module.finrank_pi,Fintype.card_coe] at hr
  have ht : f.range = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hl := f.range.finrank_le
    rw [show Module.finrank ℝ (E d) = d from finrank_euclideanSpace_fin] at hl ⊢
    omega
  obtain ⟨w,hw⟩ := (LinearMap.range_eq_top.mp ht) (u-v)
  have hz (i : Z) : ⟪u-v,i.val-c⟫ = 0 := by
    have h0 : ⟪u-v,radial c i⟫ = 0 := by rw [inner_sub_left,h,sub_self]
    rw [radial, real_inner_smul_right] at h0
    exact (mul_eq_zero.mp h0).resolve_left (by positivity)
  have h0 : ⟪u-v,u-v⟫ = 0 := by
    conv_lhs => rhs; rw [← hw]
    change ⟪u-v, ∑ i : Z, w i • (i.val - c)⟫ = 0
    simp only [inner_sum,real_inner_smul_right,hz,mul_zero,sum_const_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

#print axioms OnSphere.determine
end ContactProofs.PaperA
