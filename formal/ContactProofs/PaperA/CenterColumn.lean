/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.CenterShift

/-! # Centering a column of I+B -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℝ}

def rowSq (B : Matrix ι ι ℝ) (i : ι) := ∑ j, B i j ^ 2

def rowExcess (B : Matrix ι ι ℝ) (i : ι) := max (rowSq B i - 1) 0

theorem vec_nonnegative (hb : ∀ i j, 0 ≤ B i j) {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i)
    (i : ι) : 0 ≤ (B *ᵥ v) i := sum_nonneg fun j _ => mul_nonneg (hb i j) (hv j)

/-- The uncentered form is 1−aᵢ−(B³)ᵢᵢ. Discard the last nonpositive term. -/
theorem column_energy (hs : B.IsHermitian) (hb : ∀ i j, 0 ≤ B i j) (h0 : ∀ i, B i i = 0)
    (i : ι) : energy B (Pi.single i 1 + B.col i) ≤ 1 - rowSq B i := by
  have he : (1-B) *ᵥ (Pi.single i 1 + B.col i) = Pi.single i 1 - B *ᵥ B.col i := by
    rw [sub_mulVec,one_mulVec,mulVec_add,mulVec_single_one]
    abel
  have hc : B.col i ⬝ᵥ B.col i = rowSq B i := by
    unfold dotProduct rowSq
    apply sum_congr rfl
    intro j _
    have h : B j i = B i j := by simpa using hs.apply i j
    change B j i * B j i = _
    rw [h,sq]
  have hpos : 0 ≤ B.col i ⬝ᵥ (B *ᵥ B.col i) := sum_nonneg fun j _ =>
    mul_nonneg (hb j i) (vec_nonnegative hb (v := B.col i) (fun k => hb k i) j)
  have hdiag : B.col i i = 0 := h0 i
  rw [energy,he,add_dotProduct,dotProduct_sub,dotProduct_sub,
    hermitian_swap hs (Pi.single i 1) (B.col i),mulVec_single_one,hc,
    dotProduct_single_one (B.col i),hdiag,single_one_dotProduct,Pi.single_eq_same]
  linarith

/-- The contribution of one row to the positive part estimate.
The inequality is multiplied by m² to avoid any division. -/
theorem centered_column (hc : CenteredPSD B) (hs : B.IsHermitian)
    (hb : ∀ i j, 0 ≤ B i j) (h0 : ∀ i, B i i = 0)
    (hm : 0 < (Fintype.card ι : ℝ)) (i : ι) :
    let m := (Fintype.card ι : ℝ)
    let r := rowSums B
    m^2 * rowExcess B i ≤
      2*m*((1+r i)*(B *ᵥ r) i) + max (m - ∑ j, r j) 0 * (1+r i)^2 := by
  let m := (Fintype.card ι : ℝ)
  let r := rowSums B
  let y := Pi.single i 1 + B.col i
  let z := max (m - ∑ j, r j) 0
  have hm' : 0 < m := hm
  have hr : 0 ≤ r i := rowSums_nonneg hb i
  have hv : 0 ≤ (B *ᵥ r) i := vec_nonnegative hb (rowSums_nonneg hb) i
  have hz : 0 ≤ z := le_max_right _ _
  have ht : (∑ j, y j) = 1 + r i := by
    unfold y
    rw [sum_eq_ones,dotProduct_add,dotProduct_single_one,
      ← mulVec_single_one,hermitian_swap hs,single_one_dotProduct]
    rfl
  have hu : rowSums B ⬝ᵥ y = r i + (B *ᵥ r) i := by
    unfold y
    rw [dotProduct_add,dotProduct_single_one,← mulVec_single_one,hermitian_swap hs,
      single_one_dotProduct]
  change m^2 * max (rowSq B i - 1) 0 ≤ 2*m*((1+r i)*(B *ᵥ r) i) + z*(1+r i)^2
  by_cases h : rowSq B i ≤ 1
  · rw [max_eq_right (sub_nonpos.mpr h),mul_zero]
    positivity
  rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge h))]
  have he : 0 ≤ m^2*energy B y + 2*m*(1+r i)*(r i+(B *ᵥ r) i) -
      (m+∑ j, r j)*(1+r i)^2 := by
    have h' := hc.recenter hs hm y
    change 0 ≤ m^2*energy B y + 2*m*(∑ j, y j)*(rowSums B ⬝ᵥ y) -
      (m+∑ j, r j)*(∑ j, y j)^2 at h'
    rwa [ht,hu] at h'
  have hl : energy B y ≤ 1 - rowSq B i := column_energy hs hb h0 i
  have h₁ := mul_le_mul_of_nonneg_left hl (sq_nonneg m)
  have h₂ := mul_le_mul_of_nonneg_right (show m - (∑ j, r j) ≤ z from le_max_left _ _)
    (sq_nonneg (1+r i))
  linarith only [he,h₁,h₂,show 0 ≤ m*(1+r i) by positivity]

#print axioms column_energy
#print axioms centered_column

end ContactProofs.PaperA
