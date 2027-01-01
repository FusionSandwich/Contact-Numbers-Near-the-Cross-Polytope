/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Values.Dependence

/-! # Eleven §3, distances across a common facet

Four sites form a unit simplex except possibly for their last edge.
For the two distinct unit completions of this facet we compute the
sum of their squared distances to an arbitrary test point. This uses
one affine dependence, with no choice of coordinates on the circle. -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.Next

def sqd (x y : E 4) : ℝ := dist x y ^ 2

@[simp] theorem sqd_self (x : E 4) : sqd x x = 0 := by simp [sqd]

theorem sqd_comm (x y : E 4) : sqd x y = sqd y x := by rw [sqd,sqd,dist_comm]

theorem sqd_unit {x y : E 4} (h : dist x y = 1) : sqd x y = 1 := by simp [sqd,h]

theorem sqd_pos {x y : E 4} (h : x ≠ y) : 0 < sqd x y :=
  sq_pos_of_pos (dist_pos.mpr h)

theorem six_rows (a b p q z w : E 4) :
    ∃ A B P Q Z W k : ℝ, A + B + P + Q + Z + W = 0 ∧
      (A ≠ 0 ∨ B ≠ 0 ∨ P ≠ 0 ∨ Q ≠ 0 ∨ Z ≠ 0 ∨ W ≠ 0) ∧
      ∀ x : E 4, (1 - sqd x a)*A + (1 - sqd x b)*B + (1 - sqd x p)*P +
        (1 - sqd x q)*Q + (1 - sqd x z)*Z + (1 - sqd x w)*W = k := by
  let v : Fin 6 → E 4 := ![a,b,p,q,z,w]
  let u : Fin 6 → E 4 × ℝ := fun i => (v i,1)
  have hn : ¬ LinearIndependent ℝ u := by
    intro hi
    have ht := hi.fintype_card_le_finrank
    rw [Module.finrank_prod,Module.finrank_self,Fintype.card_fin,
      show Module.finrank ℝ (E 4) = 4 from finrank_euclideanSpace_fin] at ht
    omega
  rw [Fintype.linearIndependent_iff] at hn
  push Not at hn
  obtain ⟨f,hf,i,hi⟩ := hn
  have hs : ∑ i, f i = 0 := by
    have h := congrArg Prod.snd hf
    rw [Prod.snd_sum] at h
    change (∑ i, f i * (1:ℝ)) = 0 at h
    simpa using h
  have hv : ∑ i, f i • v i = 0 := by
    have h := congrArg Prod.fst hf
    rw [Prod.fst_sum] at h
    exact h
  let k := -∑ i, f i * ‖v i‖ ^ 2
  have ht (x : E 4) : ∑ i, (1 - sqd x (v i)) * f i = k := by
    calc
      _ = ∑ i, ((1 - ‖x‖^2) * f i - f i * ‖v i‖^2 + 2 * ⟪x,f i • v i⟫) := by
        refine sum_congr rfl fun i _ => ?_
        rw [sqd, Values.dist_formula, real_inner_smul_right]
        ring
      _ = k := by
        rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← inner_sum,hs,hv]
        simp [k]
  refine ⟨f 0,f 1,f 2,f 3,f 4,f 5,k,?_,?_,?_⟩
  · simp [Fin.sum_univ_succ] at hs
    linarith
  · by_contra! he
    obtain ⟨h0,h1,h2,h3,h4,h5⟩ := he
    fin_cases i <;> exact hi (by assumption)
  · intro x
    have h := ht x
    simp [Fin.sum_univ_succ,v] at h
    linarith

/-- Eleven §3, the four-pair calculation, with the last edge of the
facet left as a parameter. The formula holds even for a nonunit chord. -/
theorem reflection {a b p q z w : E 4}
    (hab : sqd a b = 1) (hap : sqd a p = 1) (haq : sqd a q = 1)
    (hbp : sqd b p = 1) (hbq : sqd b q = 1) (hpq : p ≠ q)
    (hza : sqd z a = 1) (hzb : sqd z b = 1) (hzp : sqd z p = 1) (hzq : sqd z q = 1)
    (hwa : sqd w a = 1) (hwb : sqd w b = 1) (hwp : sqd w p = 1) (hwq : sqd w q = 1)
    (hzw : z ≠ w) (x : E 4) :
    (3 - sqd p q) * (sqd x z + sqd x w) =
      (2 - sqd p q) * (1 + sqd x a + sqd x b) + sqd x p + sqd x q := by
  obtain ⟨A,B,P,Q,Z,W,k,hs,hn,hr⟩ := six_rows a b p q z w
  have ha := hr a
  have hb := hr b
  have hp := hr p
  have hq := hr q
  have hz := hr z
  have hw := hr w
  rw [sqd_self,hab,hap,haq,sqd_comm a z,hza,sqd_comm a w,hwa] at ha
  rw [sqd_comm b a,hab,sqd_self,hbp,hbq,sqd_comm b z,hzb,sqd_comm b w,hwb] at hb
  rw [sqd_comm p a,hap,sqd_comm p b,hbp,sqd_self,sqd_comm p z,hzp,sqd_comm p w,hwp] at hp
  rw [sqd_comm q a,haq,sqd_comm q b,hbq,sqd_comm q p,sqd_self,
    sqd_comm q z,hzq,sqd_comm q w,hwq] at hq
  rw [hza,hzb,hzp,hzq,sqd_self] at hz
  rw [hwa,hwb,hwp,hwq,sqd_comm w z,sqd_self] at hw
  have ea : A = k := by linarith only [ha]
  have eb : B = k := by linarith only [hb]
  have ep : P = Q := by
    apply mul_left_cancel₀ (sqd_pos hpq).ne'
    linarith only [hp,hq]
  have ez : Z = W := by
    apply mul_left_cancel₀ (sqd_pos hzw).ne'
    linarith only [hz,hw]
  subst A
  subst B
  subst Q
  subst W
  have ek : k = (2 - sqd p q) * P := by linarith only [hp]
  have et : Z = -(3 - sqd p q) * P := by linarith only [hs,ek]
  have hP : P ≠ 0 := by
    intro h
    rw [h,mul_zero] at ek et
    simp [h,ek,et] at hn
  apply mul_right_cancel₀ hP
  have he := hr x
  rw [ek,et] at he
  linear_combination he

#print axioms reflection

end ContactProofs.Next
