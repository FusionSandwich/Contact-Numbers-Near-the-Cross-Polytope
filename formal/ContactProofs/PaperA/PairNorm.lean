/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.CenterColumn

/-! # Energy test on the sum of the two coordinate vectors -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Matrix ι ι ℝ}

/-- Restricting to the star is enough to bound the norm of Tv.
For a nonnegative vector on a diagonal zero block use v+Tv in the form. -/
theorem block_norm (hs : T.IsHermitian) (ht : ∀ i j, 0 ≤ T i j)
    {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) (hz : v ⬝ᵥ (T *ᵥ v) = 0)
    (he : 0 ≤ energy T (v + T *ᵥ v)) :
    (T *ᵥ v) ⬝ᵥ (T *ᵥ v) ≤ v ⬝ᵥ v := by
  have hi : (1-T) *ᵥ (v + T *ᵥ v) = v - T *ᵥ (T *ᵥ v) := by
    rw [sub_mulVec,one_mulVec,mulVec_add]
    abel
  have hw := vec_nonnegative ht hv
  have hpos : 0 ≤ (T *ᵥ v) ⬝ᵥ (T *ᵥ (T *ᵥ v)) :=
    sum_nonneg fun k _ => mul_nonneg (hw k) (vec_nonnegative ht hw k)
  have h : (T *ᵥ v) ⬝ᵥ v = 0 := (dotProduct_comm _ _).trans hz
  rw [energy,hi,add_dotProduct,dotProduct_sub,dotProduct_sub,
    hermitian_swap hs v (T *ᵥ v),h] at he
  linarith only [he,hpos]

def plusVec (i j : ι) : ι → ℝ := Pi.single i 1 + Pi.single j 1

theorem plusVec_apply (T : Matrix ι ι ℝ) (i j k : ι) :
    (T *ᵥ plusVec i j) k = T k i + T k j := by
  rw [plusVec,mulVec_add,mulVec_single_one,mulVec_single_one]
  try rfl

theorem plus_norm (hs : T.IsHermitian) (ht : ∀ i j, 0 ≤ T i j)
    (h0 : ∀ i, T i i = 0) {i j : ι} (hn : i ≠ j) (hz : T i j = 0)
    (he : 0 ≤ energy T (plusVec i j + T *ᵥ plusVec i j)) :
    (∑ k, (T k i + T k j)^2) ≤ 2 := by
  have hv (k : ι) : 0 ≤ plusVec i j k := by
    have h (l : ι) : 0 ≤ (Pi.single l (1:ℝ) : ι → ℝ) k := by
      by_cases h : k = l
      · subst k; simp
      · rw [Pi.single_eq_of_ne h]
    exact add_nonneg (h _) (h _)
  have hv0 : plusVec i j ⬝ᵥ (T *ᵥ plusVec i j) = 0 := by
    have hji : T j i = 0 := by simpa [hz] using hs.apply i j
    change (Pi.single i 1 + Pi.single j 1) ⬝ᵥ (T *ᵥ plusVec i j) = 0
    rw [add_dotProduct,single_one_dotProduct,single_one_dotProduct,
      plusVec_apply,plusVec_apply,h0,h0,hz,hji]
    norm_num
  have h2 : plusVec i j ⬝ᵥ plusVec i j = 2 := by
    rw [plusVec,add_dotProduct,single_one_dotProduct,single_one_dotProduct]
    norm_num [Pi.single_eq_of_ne hn,Pi.single_eq_of_ne (Ne.symm hn)]
  have h := block_norm hs ht hv hv0 he
  rw [h2] at h
  simpa only [dotProduct,plusVec_apply,sq] using h

#print axioms block_norm
#print axioms plus_norm

end ContactProofs.PaperA
