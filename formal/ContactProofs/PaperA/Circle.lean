/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Statements

/-! # The circle estimate of Lemma `lem:geometry`

A polynomial in the inner product gives the chord bound without choosing
a cyclic ordering. Its nonconstant terms are sums of squares of the first
three circular harmonics. -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA.Circle

variable {ι : Type*} [Fintype ι]

def test (r t : ℝ) : ℝ := 2 * (4 * t - r) * (t + r) ^ 2

private theorem expansion (x y a b r : ℝ) (h : x^2 + y^2 = r) (k : a^2 + b^2 = r) :
    test r (x*a + y*b) =
      5*r^3 + 10*r^2*(x*a + y*b) +
      7*r*((x^2-y^2)*(a^2-b^2) + (2*x*y)*(2*a*b)) +
      2*((x^3-3*x*y^2)*(a^3-3*a*b^2) + (3*x^2*y-y^3)*(3*a^2*b-b^3)) := by
  have h₂ : (x^2-y^2)*(a^2-b^2) + (2*x*y)*(2*a*b) =
      2*(x*a+y*b)^2 - r*r := by
    calc
      _ = 2*(x*a+y*b)^2 - (x^2+y^2)*(a^2+b^2) := by ring
      _ = _ := by rw [h,k]
  have h₃ : (x^3-3*x*y^2)*(a^3-3*a*b^2) + (3*x^2*y-y^3)*(3*a^2*b-b^3) =
      4*(x*a+y*b)^3 - 3*(r*r)*(x*a+y*b) := by
    calc
      _ = 4*(x*a+y*b)^3 - 3*((x^2+y^2)*(a^2+b^2))*(x*a+y*b) := by ring
      _ = _ := by rw [h,k]
  rw [test,h₂,h₃]
  ring

private theorem positive (u v : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, (u i * u j + v i * v j) := by
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

private theorem lower (x y : ι → ℝ) {r : ℝ} (hr : 0 < r)
    (hn : ∀ i, x i ^ 2 + y i ^ 2 = r) :
    5 * r^3 * (Fintype.card ι : ℝ)^2 ≤
      ∑ i, ∑ j, test r (x i * x j + y i * y j) := by
  let u := fun i => x i ^ 2 - y i ^ 2
  let v := fun i => 2 * x i * y i
  let p := fun i => x i ^ 3 - 3 * x i * y i ^ 2
  let q := fun i => 3 * x i ^ 2 * y i - y i ^ 3
  have he (i j : ι) : test r (x i * x j + y i * y j) =
      5*r^3 + 10*r^2*(x i*x j + y i*y j) + 7*r*(u i*u j + v i*v j) +
        2*(p i*p j + q i*q j) :=
    expansion _ _ _ _ _ (hn i) (hn j)
  have scale (c : ℝ) (a b : ι → ℝ) (hc : 0 ≤ c) :
      0 ≤ ∑ i, ∑ j, c * (a i*a j + b i*b j) := by
    simp only [← mul_sum]
    exact mul_nonneg hc (positive a b)
  simp_rw [he]
  rw [show 5 * r^3 * (Fintype.card ι : ℝ)^2 = ∑ _i : ι, ∑ _j : ι, 5*r^3 by
    simp only [sum_const, card_univ, nsmul_eq_mul]; ring]
  have add (a b : ι → ι → ℝ) :
      (∑ i, ∑ j, (a i j + b i j)) = (∑ i, ∑ j, a i j) + (∑ i, ∑ j, b i j) := by
    simp only [sum_add_distrib]
  rw [add, add, add]
  exact le_trans (le_trans (le_add_of_nonneg_right (scale (10*r^2) x y (by positivity)))
    (le_add_of_nonneg_right (scale (7*r) u v (by positivity))))
    (le_add_of_nonneg_right (scale 2 p q (by positivity)))

/-- On a circle of squared radius r, a squared chord at least 3r/2
allows at most four points. -/
theorem bound (x y : ι → ℝ) {r : ℝ} (hr : 0 < r)
    (hn : ∀ i, x i ^ 2 + y i ^ 2 = r)
    (hs : ∀ i j, i ≠ j → 4 * (x i * x j + y i * y j) ≤ r) :
    Fintype.card ι ≤ 4 := by
  have row (i : ι) :
      (∑ j, test r (x i * x j + y i * y j)) ≤ 24 * r ^ 3 := by
    calc
      _ ≤ ∑ j, if j = i then 24*r^3 else 0 := by
        apply sum_le_sum
        intro j _
        by_cases h : j = i
        · subst j
          rw [if_pos rfl, ← sq, ← sq, hn, test]
          exact le_of_eq (by ring)
        · rw [if_neg h, test]
          exact mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr (hs i j (Ne.symm h))))
            (sq_nonneg _)
      _ = _ := by simp
  have h := (lower x y hr hn).trans (sum_le_sum fun i _ => row i)
  rw [sum_const, card_univ, nsmul_eq_mul] at h
  by_contra! hh
  have hc : (5 : ℝ) ≤ Fintype.card ι := by exact_mod_cast (show 5 ≤ Fintype.card ι by omega)
  have hp : 0 < (5 * (Fintype.card ι : ℝ) - 24) * (Fintype.card ι : ℝ) * r^3 := by
    have ht : 0 < 5 * (Fintype.card ι : ℝ) - 24 := by linarith
    have hn' : 0 < (Fintype.card ι : ℝ) := by linarith
    positivity
  linarith only [hp, h]

#print axioms bound

end ContactProofs.PaperA.Circle
