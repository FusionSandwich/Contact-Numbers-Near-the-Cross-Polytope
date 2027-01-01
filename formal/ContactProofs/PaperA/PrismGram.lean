/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Statements

/-! # Independence of the three sums of matched prism vertices -/

open Classical Finset Submodule
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

private theorem gram_cancel {a b c r s t : ℝ}
    (ha : 0 ≤ a) (ha' : a < 4/3) (hb : 0 ≤ b) (hb' : b < 4/3)
    (hc : 0 ≤ c) (hc' : c < 4/3)
    (h1 : 8/3*r + a*s + b*t = 0)
    (h2 : a*r + 8/3*s + c*t = 0)
    (h3 : b*r + c*s + 8/3*t = 0) : r = 0 := by
  have hp : 0 < (8/3:ℝ)*((8/3)^2-a^2-b^2-c^2) + 2*a*b*c := by
    have h : 0 < (8/3:ℝ)^2-a^2-b^2-c^2 := by nlinarith
    positivity
  exact (mul_eq_zero.mp (show ((8/3:ℝ)*((8/3)^2-a^2-b^2-c^2) + 2*a*b*c) * r = 0 by
    linear_combination ((8/3)^2-c^2)*h1 + (b*c-8/3*a)*h2 + (a*c-8/3*b)*h3)).resolve_left hp.ne'

theorem prism_independent (x y z : E 3) (hx : ⟪x,x⟫ = 8/3) (hy : ⟪y,y⟫ = 8/3)
    (hz : ⟪z,z⟫ = 8/3)
    (hxy : 0 ≤ ⟪x,y⟫) (hxy' : ⟪x,y⟫ < 4/3)
    (hyz : 0 ≤ ⟪y,z⟫) (hyz' : ⟪y,z⟫ < 4/3)
    (hzx : 0 ≤ ⟪z,x⟫) (hzx' : ⟪z,x⟫ < 4/3) :
    ∀ r s t : ℝ, r • x + s • y + t • z = 0 → r = 0 ∧ s = 0 ∧ t = 0 := by
  intro r s t h
  have step (u : E 3) : r * ⟪x,u⟫ + s * ⟪y,u⟫ + t * ⟪z,u⟫ = 0 := by
    rw [← real_inner_smul_left,← real_inner_smul_left,← real_inner_smul_left,
      ← inner_add_left,← inner_add_left,h,inner_zero_left]
  have h₁ := step x
  have h₂ := step y
  have h₃ := step z
  rw [hx,real_inner_comm x y] at h₁
  rw [hy,real_inner_comm y z] at h₂
  rw [hz,real_inner_comm z x] at h₃
  refine ⟨gram_cancel (s := s) (t := t) hxy hxy' hzx hzx' hyz hyz' ?_ ?_ ?_,
    gram_cancel (s := t) (t := r) hyz hyz' hxy hxy' hzx hzx' ?_ ?_ ?_,
    gram_cancel (s := r) (t := s) hzx hzx' hyz hyz' hxy hxy' ?_ ?_ ?_⟩ <;>
    linarith only [h₁,h₂,h₃]

theorem prism_perp {x y z w : E 3}
    (hi : ∀ r s t : ℝ, r • x + s • y + t • z = 0 → r = 0 ∧ s = 0 ∧ t = 0)
    (hwx : ⟪w,x⟫ = 0) (hwy : ⟪w,y⟫ = 0) (hwz : ⟪w,z⟫ = 0) : w = 0 := by
  let v : Fin 3 → E 3 := ![x,y,z]
  have hl : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    rw [Fin.sum_univ_three] at ha
    obtain ⟨h1,h2,h3⟩ := hi (a 0) (a 1) (a 2) ha
    fin_cases i
    · exact h1
    · exact h2
    · exact h3
  have ht := hl.span_eq_top_of_card_eq_finrank' (by
    rw [Fintype.card_fin,show Module.finrank ℝ (E 3) = 3 from finrank_euclideanSpace_fin])
  have hm : w ∈ (Submodule.span ℝ (Set.range v))ᗮ := by
    have hsub : Submodule.span ℝ (Set.range v) ≤ (ℝ ∙ w)ᗮ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      fin_cases i
      · exact hwx
      · exact hwy
      · exact hwz
    exact (Submodule.mem_orthogonal' _ _).mpr (fun _ hu =>
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hsub hu))
  rwa [ht,Submodule.top_orthogonal_eq_bot,Submodule.mem_bot] at hm

#print axioms prism_independent
#print axioms prism_perp
end ContactProofs.PaperA
