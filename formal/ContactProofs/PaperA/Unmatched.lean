/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.WalkBound
import ContactProofs.PaperA.SpectralDeficit

/-! # The unmatched-vertex estimate -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A vertex is unmatched exactly when there is no entry above the
squared threshold one half in its row. -/
def unmatched (A : Matrix ι ι ℝ) : Finset ι :=
  univ.filter fun i => ∀ j, A i j ^ 2 ≤ 1/2

theorem walk_unmatched (A : Matrix ι ι ℝ) (v : ι) (hv : rowSq A v ≤ 1) :
    (if v ∈ unmatched A then (1:ℝ) else 0) ≤
      2*walkWeight A v + 3*(1-rowSq A v) := by
  by_cases h : v ∈ unmatched A
  · rw [if_pos h,walk_identity]
    have ht : (∑ i, A v i ^ 4) ≤ (1/2)*rowSq A v := by
      rw [rowSq,mul_sum]
      apply sum_le_sum
      intro i _
      rw [show A v i ^ 4 = A v i ^ 2 * A v i ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right ((mem_filter.mp h).2 i) (sq_nonneg _)
    nlinarith [sq_nonneg (1-rowSq A v)]
  · rw [if_neg h]
    linarith [walk_nonneg A v]

theorem unmatched_count (A : Matrix ι ι ℝ) (ha : ∀ v, rowSq A v ≤ 1)
    {L b : ℕ} (hw : (∑ v, walkWeight A v) < 174*(L:ℝ)^2)
    (hd : (∑ v, (1-rowSq A v)) ≤ 2*(b:ℝ)+8) :
    (unmatched A).card < 348*L^2 + 3*(2*b+8) := by
  have h := sum_le_sum (s := univ) (fun v _ => walk_unmatched A v (ha v))
  have he : (univ.filter fun v => v ∈ unmatched A) = unmatched A := by ext; simp
  rw [← sum_filter,he,sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,← mul_sum,← mul_sum] at h
  have h' : ((unmatched A).card:ℝ) < 348*(L:ℝ)^2 + 3*(2*(b:ℝ)+8) := by linarith
  exact_mod_cast h'

/-- The heavy edges form a matching. -/
theorem unique_mate (A : Matrix ι ι ℝ) (ha : ∀ v, rowSq A v ≤ 1)
    {i j k : ι} (hj : 1/2 < A i j ^ 2) (hk : 1/2 < A i k ^ 2) : j = k := by
  by_contra h
  have he : (∑ x ∈ ({j,k} : Finset ι), A i x ^ 2) ≤ rowSq A i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  rw [sum_insert (by simpa using h),sum_singleton] at he
  linarith [ha i]

#print axioms unmatched_count
#print axioms unique_mate

end ContactProofs.PaperA
