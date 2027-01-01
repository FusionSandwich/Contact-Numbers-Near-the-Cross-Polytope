/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Statements

/-! Affine dependences for the near-simplex and trace arguments. -/

open scoped RealInnerProductSpace
open Finset Classical

namespace ContactProofs.Values
variable {d : ℕ}

/-- Lifting points by a constant coordinate gives an affine dependence
as soon as there are more than d+1 points. -/
theorem dependence (X : Finset (E d)) (h : d + 1 < X.card) :
    ∃ f : E d → ℝ, ∑ x ∈ X, f x = 0 ∧ ∑ x ∈ X, f x • x = 0 ∧
      ∃ x ∈ X, f x ≠ 0 := by
  let v : ↥X → E d × ℝ := fun x => (x.1,1)
  have hn : ¬ LinearIndependent ℝ v := by
    intro hi
    have b := hi.fintype_card_le_finrank
    rw [Module.finrank_prod] at b
    simp [E] at b
    omega
  rw [Fintype.linearIndependent_iff] at hn
  push Not at hn
  obtain ⟨g,hg,x,hx⟩ := hn
  let f : E d → ℝ := fun y => if hy : y ∈ X then g ⟨y,hy⟩ else 0
  have hf (z : ↥X) : f z.1 = g z := dite_eq_left z.2
  refine ⟨f,?_,?_,x.1,x.2,by rw [hf]; exact hx⟩
  · have he := congrArg Prod.snd hg
    rw [Prod.snd_sum] at he
    change (∑ z : ↥X, g z * (1 : ℝ)) = 0 at he
    rw [← X.sum_attach f, attach_eq_univ]
    refine Eq.trans (sum_congr rfl fun z _ => ?_) he
    exact (hf z).trans (mul_one _).symm
  · have he := congrArg Prod.fst hg
    rw [Prod.fst_sum] at he
    change (∑ z : ↥X, g z • z.1) = 0 at he
    rw [← X.sum_attach (fun y => f y • y), attach_eq_univ]
    refine Eq.trans (sum_congr rfl fun z _ => ?_) he
    rw [hf z]

theorem dist_formula (x y : E d) :
    dist x y ^ 2 = ‖x‖^2 + ‖y‖^2 - 2 * ⟪x,y⟫ := by
  rw [dist_eq_norm, norm_sub_sq_real]
  ring

/-- Any affine dependence has constant potential on the whole space. -/
theorem potential {X : Finset (E d)} {f : E d → ℝ}
    (hs : ∑ y ∈ X, f y = 0) (hv : ∑ y ∈ X, f y • y = 0) :
    ∃ c : ℝ, ∀ x : E d, ∑ y ∈ X, f y * (1 - dist x y ^ 2) = c := by
  refine ⟨-∑ y ∈ X, f y * ‖y‖^2, fun x => ?_⟩
  calc
    _ = ∑ y ∈ X, ((1 - ‖x‖^2) * f y - f y * ‖y‖^2 + 2 * ⟪x,f y • y⟫) := by
      refine sum_congr rfl fun y _ => ?_
      rw [dist_formula, real_inner_smul_right]
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← inner_sum, hs, hv]
      simp

end ContactProofs.Values
