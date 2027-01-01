/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.PetersenMatrix

/-! # The image and rank in equation (star) -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA.Petersen

open Matrix

theorem sum_ten (f : V → ℝ) : (∑ i, f i) =
    f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + f 9)))))))) := by
  simp [V,Fin.sum_univ_succ]
  try rfl

theorem sum_five (f : I → ℝ) : (∑ i, f i) =
    f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  simp [I,Fin.sum_univ_succ]
  try rfl

theorem mass (z : I → ℝ) : (∑ i, stars z i) = 4 * ∑ a, z a := by
  rw [sum_ten,sum_five]
  norm_num [stars_apply,edge] <;> ring

set_option maxHeartbeats 1000000 in
theorem row (z : I → ℝ) (a : I) :
    (∑ i, flag a i * stars z i) = 3*z a + ∑ b, z b := by
  rw [sum_ten,sum_five]
  fin_cases a <;> norm_num [flag,incident,stars_apply,edge] <;> ring

theorem stars_injective : Function.Injective stars := by
  intro z t h
  have he := mass z
  rw [h,mass] at he
  funext a
  have hu := row z a
  rw [h,row] at hu
  linarith

def solution (z : I → ℝ) (i : V) := (stars z i - ∑ a, z a)/3

theorem count_flag (a : I) : (∑ i, flag a i) = 4 := by
  rw [sum_ten]
  fin_cases a <;> norm_num [flag,incident,edge]

theorem solve (z : I → ℝ) : M *ᵥ solution z = stars z := by
  rw [factor]
  apply congrArg stars
  funext a
  have h1 : (∑ i, flag a i * solution z i) = ((3*z a + ∑ b, z b) - 4 * ∑ b, z b)/3 := by
    rw [← row z a,← count_flag a,sum_mul,← sum_sub_distrib,sum_div]
    refine sum_congr rfl fun i _ => ?_
    unfold solution
    ring
  have h2 : (∑ i, solution z i) = (4 * (∑ b, z b) - 10 * ∑ b, z b)/3 := by
    unfold solution
    rw [← sum_div,sum_sub_distrib,mass,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
  unfold coeff
  rw [h1,h2]
  ring

theorem image : M.mulVecLin.range = stars.range := by
  apply le_antisymm
  · rintro _ ⟨y,rfl⟩
    exact ⟨coeff y,(factor y).symm⟩
  · rintro _ ⟨z,rfl⟩
    exact ⟨solution z,solve z⟩

theorem rank_five : M.rank = 5 := by
  change Module.finrank ℝ M.mulVecLin.range = 5
  rw [image]
  have hr := stars.finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot.mpr stars_injective,Module.finrank_pi] at hr
  simpa [I] using hr

#print axioms solve
#print axioms image
#print axioms rank_five

end ContactProofs.PaperA.Petersen
