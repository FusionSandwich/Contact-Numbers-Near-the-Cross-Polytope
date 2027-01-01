/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Energy

/-! # The centered inequalities for the trimmed matrix -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℝ}

/-- Vector of row sums, with the matrix already scaled as in the proof. -/
def rowSums (B : Matrix ι ι ℝ) : ι → ℝ := B *ᵥ (1 : ι → ℝ)

theorem rowSums_apply (B : Matrix ι ι ℝ) (i : ι) :
    rowSums B i = ∑ j, B i j := by simp [rowSums,mulVec,dotProduct]

theorem rowSums_nonneg (hb : ∀ i j, 0 ≤ B i j) (i : ι) : 0 ≤ rowSums B i := by
  rw [rowSums_apply]
  exact sum_nonneg (fun _ _ => hb _ _)

theorem sum_eq_ones (x : ι → ℝ) : (∑ i, x i) = (1 : ι → ℝ) ⬝ᵥ x := by
  simp [dotProduct]

theorem hermitian_swap (hs : B.IsHermitian) (x y : ι → ℝ) :
    x ⬝ᵥ (B *ᵥ y) = y ⬝ᵥ (B *ᵥ x) := by
  have h := hs.star_dotProduct_mulVec_comm x y
  first | simpa using h | simpa using h.symm

theorem rowSums_dot (hs : B.IsHermitian) (x : ι → ℝ) :
    rowSums B ⬝ᵥ x = ∑ i, (B *ᵥ x) i := by
  rw [sum_eq_ones,hermitian_swap hs]
  exact dotProduct_comm _ _

/-- Expand the centered form once, for both the Perron vector and
the column of I+B. -/
theorem CenteredPSD.recenter (hc : CenteredPSD B) (hs : B.IsHermitian)
    (hm : 0 < (Fintype.card ι : ℝ)) (x : ι → ℝ) :
    let m := (Fintype.card ι : ℝ)
    let s := ∑ i, x i
    let r := rowSums B
    0 ≤ m^2 * energy B x + 2*m*s*(r ⬝ᵥ x) - (m + ∑ i, r i)*s^2 := by
  let m := (Fintype.card ι : ℝ)
  let s := ∑ i, x i
  let a := s/m
  let e : ι → ℝ := 1
  have ha : a*m = s := div_mul_cancel₀ _ hm.ne'
  have hz : (∑ i, (x - a • e) i) = 0 := by
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,e,Pi.one_apply,mul_one,
      sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    exact sub_eq_zero.mpr (by rw [mul_comm]; exact ha.symm)
  have he (v : ι → ℝ) : e ⬝ᵥ v = ∑ i, v i := (sum_eq_ones v).symm
  have h₁ : e ⬝ᵥ ((1-B) *ᵥ x) = s - (rowSums B ⬝ᵥ x) := by
    rw [sub_mulVec,one_mulVec,dotProduct_sub,he,he,rowSums_dot hs]
  have h₂ : x ⬝ᵥ ((1-B) *ᵥ e) = s - (rowSums B ⬝ᵥ x) :=
    (hermitian_swap (isHermitian_one.sub hs) _ _).trans h₁
  have h₃ : energy B e = m - ∑ i, rowSums B i := by
    rw [energy,sub_mulVec,one_mulVec,dotProduct_sub,he,he]
    simp only [e,Pi.one_apply,sum_const,card_univ,nsmul_eq_mul,mul_one,m,rowSums]
  have hh : energy B (x-a • e) = energy B x -
      2*a*(s - (rowSums B ⬝ᵥ x)) + a^2*energy B e := by
    unfold energy
    rw [mulVec_sub,mulVec_smul,sub_dotProduct,smul_dotProduct,dotProduct_sub,
      dotProduct_sub,dotProduct_smul,dotProduct_smul,h₁,h₂]
    simp only [smul_eq_mul]
    ring
  have h := hc _ hz
  rw [hh,h₃] at h
  change 0 ≤ m^2*energy B x + 2*m*s*(rowSums B ⬝ᵥ x) - (m+∑ i, rowSums B i)*s^2
  have h' := mul_nonneg (sq_nonneg m) h
  rw [← ha] at h' ⊢
  linarith only [h']

#print axioms CenteredPSD.recenter

end ContactProofs.PaperA
