/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Sphere
import ContactProofs.PaperA.Blocks

/-! # Positive dependences and the center in Lemma `lem:extract` -/

open Classical Matrix Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {Z : Finset (E d)} {c : E d} {u : Z → ℝ}

/-- Kernel vectors annihilate the translated first moment. -/
theorem OnSphere.balance (hc : OnSphere Z c) (hk : (1 - N Z) *ᵥ u = 0) :
    (∑ i : Z, u i • (i.val - c)) = 0 := by
  let p : Z → E d := fun i => i.val - c
  let m := weighted p u
  have hz (i : Z) : ⟪p i, m⟫ = 0 := by
    have he := hc.mulVec u i
    rw [hk, Pi.zero_apply] at he
    change 0 = 2 * ⟪p i, m⟫ at he
    linarith
  have h : ⟪m, m⟫ = 0 := by
    change ⟪∑ i, u i • p i, m⟫ = 0
    rw [sum_inner]
    exact sum_eq_zero fun i _ => by rw [real_inner_smul_left, hz, mul_zero]
  rw [real_inner_self_eq_norm_sq] at h
  exact (show m = 0 from norm_eq_zero.mp (by nlinarith))

/-- Weighted excess of squared distances over one. No normalization is needed. -/
theorem OnSphere.weighted_excess (hc : OnSphere Z c) (hk : (1 - N Z) *ᵥ u = 0)
    (x : E d) :
    ∑ i : Z, u i * (dist x i.val ^ 2 - 1) =
      (∑ i, u i) * (dist x c ^ 2 - 1 / 2) := by
  have hz : (∑ i : Z, u i * ⟪x - c, i.val - c⟫) = 0 := by
    simpa only [inner_sum, real_inner_smul_right, inner_zero_right] using
      congrArg (fun v : E d => ⟪x - c, v⟫) (hc.balance hk)
  calc
    _ = ∑ i : Z, (u i * (dist x c ^ 2 - 1 / 2) - 2 * (u i * ⟪x - c, i.val - c⟫)) := by
      apply sum_congr rfl
      intro i _
      have hi := hc i.val i.property
      rw [dist_eq_norm] at hi
      have he : x - i.val = (x - c) - (i.val - c) := by abel
      rw [dist_eq_norm, he, norm_sub_sq_real, hi, dist_eq_norm]
      ring
    _ = _ := by rw [sum_sub_distrib, ← sum_mul, ← mul_sum, hz, mul_zero, sub_zero]

/-- An exterior point cannot touch the entire support of a positive dependence. -/
theorem OnSphere.misses_support (hc : OnSphere Z c) {C : Finset Z}
    (hs : Supported C u) (hp : 0 < ∑ i, u i) (hk : (1 - N Z) *ᵥ u = 0)
    {x : E d} (hx : dist x c ^ 2 ≠ 1 / 2) :
    ∃ i ∈ C, dist x i.val ≠ 1 := by
  by_contra! h
  have he : (∑ i : Z, u i * (dist x i.val ^ 2 - 1)) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ C
    · rw [h i hi, one_pow, sub_self, mul_zero]
    · rw [hs i hi, zero_mul]
  rw [hc.weighted_excess hk x] at he
  exact hx (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hp.ne'))

/-- The strict outer-radius inequality of equation (outside). -/
theorem OnSphere.outside_radius (hc : OnSphere Z c) (hu : ∀ i, 0 ≤ u i)
    (hp : 0 < ∑ i, u i) (hk : (1 - N Z) *ᵥ u = 0)
    {x : E d} (hx : dist x c ^ 2 ≠ 1 / 2) (hsep : ∀ y ∈ Z, 1 ≤ dist x y) :
    1 / 2 < dist x c ^ 2 := by
  have h : 0 ≤ (∑ i, u i) * (dist x c ^ 2 - 1 / 2) := by
    rw [← hc.weighted_excess hk x]
    apply sum_nonneg
    intro i _
    exact mul_nonneg (hu i) (by nlinarith [hsep i.val i.property])
  exact lt_of_le_of_ne (by nlinarith) (Ne.symm hx)

#print axioms OnSphere.balance
#print axioms OnSphere.misses_support

end ContactProofs.PaperA
