/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.CenterColumn

/-! # Bounding squared two-step walks by the fourth moment -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

open Matrix
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem embedded_sum {f : ι → ℝ} {g : κ → ℝ} {p : ι → κ} (hp : Function.Injective p)
    (hg : ∀ i, 0 ≤ g i) (h : ∀ i, f i ≤ g (p i)) : ∑ i, f i ≤ ∑ i, g i := by
  refine (sum_le_sum (s := univ) (fun i _ => h i)).trans ?_
  rw [← sum_image hp.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hg i)

theorem sum_individual_squares (x : κ → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (∑ i, x i ^ 2) ≤ (∑ i, x i)^2 := by
  rw [sq (∑ i, x i),sum_mul]
  apply sum_le_sum
  intro i _
  rw [sq]
  exact mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => hx j) (mem_univ i)) (hx i)

/-- Weight retained in a row after deleting the walks that return to
their starting vertex. -/
def walkWeight (A : Matrix ι ι ℝ) (v : ι) :=
  ∑ i, ∑ j, if i = j then (0:ℝ) else (A v i * A v j)^2

theorem walk_nonneg (A : Matrix ι ι ℝ) (v : ι) : 0 ≤ walkWeight A v := by
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
  split <;> positivity

theorem walk_identity (A : Matrix ι ι ℝ) (v : ι) :
    walkWeight A v = rowSq A v ^ 2 - ∑ i, A v i ^ 4 := by
  have he (i j : ι) :
      (if i = j then (0:ℝ) else (A v i * A v j)^2) =
        A v i ^ 2 * A v j ^ 2 - (if j = i then A v i ^ 4 else 0) := by
    by_cases h : i = j
    · subst j; simp <;> ring
    · rw [if_neg h,if_neg (Ne.symm h),sub_zero,mul_pow]
  unfold walkWeight rowSq
  simp only [he,sum_sub_distrib,Fintype.sum_ite_eq',← mul_sum,← sum_mul]
  ring

/-- Restrict the endpoints and then the intermediate vertex. All omitted
products of two-step walk weights are nonnegative. -/
theorem walk_bound {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ} {p : ι → κ}
    (hp : Function.Injective p) (hs : B.IsHermitian) (hb : ∀ i j, 0 ≤ B i j)
    (he : ∀ i j, A i j = B (p i) (p j)) :
    (∑ v, walkWeight A v) ≤ ∑ i, ∑ j, ((1-B^2 : Matrix κ κ ℝ) i j)^2 := by
  unfold walkWeight
  rw [sum_comm]
  apply embedded_sum hp (fun _ => sum_nonneg fun _ _ => sq_nonneg _)
  intro i
  rw [sum_comm]
  apply embedded_sum hp (fun _ => sq_nonneg _)
  intro j
  by_cases hij : i = j
  · simp only [if_pos hij,sum_const_zero]
    exact sq_nonneg _
  simp only [if_neg hij]
  rw [Matrix.sub_apply,Matrix.one_apply_ne (hp.ne hij),zero_sub,neg_sq,sq B,Matrix.mul_apply]
  refine le_trans ?_ (sum_individual_squares (fun v => B (p i) v * B v (p j))
    (fun _ => mul_nonneg (hb _ _) (hb _ _)))
  apply embedded_sum hp (fun _ => sq_nonneg _)
  intro v
  have hv : B (p v) (p i) = B (p i) (p v) := by simpa using hs.apply (p i) (p v)
  rw [he,he,hv]

#print axioms walk_identity
#print axioms walk_bound

end ContactProofs.PaperA
