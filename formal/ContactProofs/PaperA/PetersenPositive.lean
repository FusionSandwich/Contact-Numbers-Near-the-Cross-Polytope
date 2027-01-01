/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.PetersenRange

/-! # Nonnegative columns of the Petersen matrix -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA.Petersen

open Matrix
variable {z : I → ℝ} {i j : V}

/-- The three disjoint edges count each remaining endpoint twice. -/
theorem disjoint_sum (z : I → ℝ) (i : V) :
    (A *ᵥ stars z) i = 2*((∑ a, z a) - stars z i) := by
  have h := congrFun (factor (stars z)) i
  rw [M,sub_mulVec,one_mulVec,Pi.sub_apply,stars_apply (coeff _)] at h
  simp only [coeff,row,mass] at h
  rw [stars_apply] at h ⊢
  linarith

theorem disjoint_lower (h : ∀ k, 0 ≤ stars z k) (i : V) :
    0 ≤ (A *ᵥ stars z) i := by
  rw [mulVec,dotProduct]
  refine sum_nonneg fun k _ => mul_nonneg ?_ (h k)
  simp only [A,Matrix.of_apply]
  split <;> norm_num

theorem upper (h : ∀ k, 0 ≤ stars z k) (i : V) : stars z i ≤ ∑ a, z a := by
  have hh := disjoint_lower h i
  rw [disjoint_sum] at hh
  linarith

theorem saturated (h : ∀ k, 0 ≤ stars z k) (hi : stars z i = ∑ a, z a)
    (he : adjacent i j = true) : stars z j = 0 := by
  have nn (k : V) (_ : k ∈ univ) : 0 ≤ A i k * stars z k := by
    refine mul_nonneg ?_ (h k)
    simp only [A,Matrix.of_apply]
    split <;> norm_num
  have hl : A i j * stars z j ≤ (A *ᵥ stars z) i := single_le_sum nn (mem_univ j)
  rw [disjoint_sum,hi,sub_self,mul_zero] at hl
  have ha : A i j = 1 := by simp [A,he]
  rw [ha,one_mul] at hl
  exact hl.antisymm (h j)

/-- A nonnegative column has a nonpositive solution. Symmetry gives the
same quadratic value for every solution. -/
theorem inverse_sign {h y : V → ℝ} (hn : ∀ i, 0 ≤ h i) (he : M *ᵥ y = h) :
    h ⬝ᵥ y ≤ 0 := by
  have hr : h ∈ M.mulVecLin.range := ⟨y,he⟩
  rw [image] at hr
  obtain ⟨z,hz⟩ := hr
  change stars z = h at hz
  rw [← hz]
  replace he : M *ᵥ y = stars z := he.trans hz.symm
  replace hn : ∀ i, 0 ≤ stars z i := fun i => by rw [hz]; exact hn i
  have hs : stars z ⬝ᵥ y = stars z ⬝ᵥ solution z := by
    calc
      _ = (M *ᵥ solution z) ⬝ᵥ y := by rw [solve]
      _ = (M *ᵥ y) ⬝ᵥ solution z := by
        simp only [dotProduct,mulVec,sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        rw [symm j i]
        ring
      _ = _ := by rw [he]
  rw [hs,dotProduct]
  refine sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hn i) ?_
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (upper hn i)) (by norm_num)

#print axioms disjoint_sum
#print axioms inverse_sign

end ContactProofs.PaperA.Petersen
