/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.PetersenRange
import ContactProofs.PaperA.Distance

/-! # Distance columns from the d+2 moments -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA.Petersen

open Matrix
open scoped RealInnerProductSpace
variable {d : ℕ} {D R X : Finset (E d)}

/-- The data after recovery of the original ten-vertex block. -/
structure Recovered {d : ℕ} (D R : Finset (E d)) where
  points : V ≃ D
  gram : ∀ i j, 1 - dist (points i).val (points j).val ^ 2 = M i j
  cross : ∀ x ∈ D, ∀ y ∈ R, dist x y = 1
  size : R.card + 5 = d+2
  sep : Separated R
  light : ∀ u : R → ℝ, u ≠ 0 → 0 < energy (N R) u

abbrev Moments (d : ℕ) := (ℝ × ℝ) × E d

def testRow (x : E d) (t : Moments d) :=
  (1 - ‖x‖^2) * t.1.1 - t.1.2 + 2 * ⟪x,t.2⟫

def moments {α : Type*} [Fintype α] (p : α → E d) :
    (α → ℝ) →ₗ[ℝ] Moments d :=
  ((total α).prod (weighted fun i => ‖p i‖^2)).prod (weighted p)

theorem evaluation {α : Type*} [Fintype α] (p : α → E d) (u : α → ℝ) (x : E d) :
    testRow x (moments p u) = ∑ i, (1 - dist x (p i)^2)*u i := by
  change (1 - ‖x‖^2) * (∑ i, u i) - weighted (fun i => ‖p i‖^2) u +
    2 * ⟪x,weighted p u⟫ = _
  simp only [weighted_apply,smul_eq_mul,inner_sum,real_inner_smul_right,mul_sum,
    ← sum_sub_distrib,← sum_add_distrib,dist_eq_norm,norm_sub_sq_real]
  exact sum_congr rfl fun i _ => by ring

theorem test_add (x : E d) (s t : Moments d) :
    testRow x (s+t) = testRow x s + testRow x t := by
  simp only [testRow,Prod.fst_add,Prod.snd_add,inner_add_right]
  ring

def liftWeights : (I → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun := solution
  map_add' z t := by
    funext i
    simp only [solution,map_add,Pi.add_apply,sum_add_distrib]
    ring
  map_smul' r z := by
    funext i
    simp only [solution,map_smul,Pi.smul_apply,smul_eq_mul,← mul_sum,RingHom.id_apply]
    ring

namespace Recovered
variable (H : Recovered D R)

def assemble : ((I → ℝ) × (R → ℝ)) →ₗ[ℝ] Moments d :=
  ((moments fun i => (H.points i).val).comp liftWeights).coprod
    (moments (fun i : R => i.val))

theorem test (z : I → ℝ) (u : R → ℝ) (x : E d) :
    testRow x (H.assemble (z,u)) =
    (∑ i, (1 - dist x (H.points i).val ^ 2)*solution z i) +
    ∑ j : R, (1 - dist x j.val ^ 2)*u j := by
  change testRow x (moments (fun i => (H.points i).val) (solution z) +
    moments (fun i : R => i.val) u) = _
  rw [test_add,evaluation,evaluation]

theorem test_D (z : I → ℝ) (u : R → ℝ) (i : V) :
    testRow (H.points i).val (H.assemble (z,u)) = stars z i := by
  rw [H.test]
  have hz (j : R) : dist (H.points i).val j.val = 1 :=
    H.cross _ (H.points i).property _ j.property
  simp only [H.gram,hz,one_pow,sub_self,zero_mul,sum_const_zero,add_zero]
  exact congrFun (solve z) i

theorem test_R (z : I → ℝ) (u : R → ℝ) (j : R) :
    testRow j.val (H.assemble (z,u)) = ((1-N R) *ᵥ u) j := by
  rw [H.test]
  have hz (i : V) : dist j.val (H.points i).val = 1 :=
    (dist_comm _ _).trans (H.cross _ (H.points i).property _ j.property)
  simp only [hz,one_pow,sub_self,zero_mul,sum_const_zero,zero_add,mulVec,dotProduct,shift_entry]

end Recovered
#print axioms Recovered.test_D
#print axioms Recovered.test_R

end ContactProofs.PaperA.Petersen
