/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Unmatched

/-! # The deficit paid by a matched pair -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

/-- In the two eigendirections of a matched block, the smaller
squared norm is at most one fifth of the larger one. -/
theorem pair_ratio {w a b : ℝ} (hw : 0 ≤ w) (hh : 1/2 < w^2)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b)
    (h : (1+w)*b ≤ (1-w)*a) : 5*(2-a-b) ≥ 4 := by
  have h₁ : 2/3 ≤ w := by nlinarith
  have h₂ := mul_nonneg (sub_nonneg.mpr h₁) (add_nonneg ha hb)
  linarith

/-- Charge two fifths per matched vertex and zero per singleton.
Here e is the row deficit of the matrix after the change of variables.
Summing over the involution counts each pair twice. -/
theorem charge_pairs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (e : ι → ℝ) (p : Equiv.Perm ι) {b : ℕ}
    (he : (∑ i, e i) ≤ 2*(b:ℝ)+8)
    (hs : ∀ i ∈ unmatched A, 0 ≤ e i ∧ p i = i)
    (hp : ∀ i ∉ unmatched A, 4 ≤ 5*(e i + e (p i))) :
    2 * (Fintype.card ι - (unmatched A).card) ≤ 5*(2*b+8) := by
  have hh (i : ι) :
      (if i ∈ unmatched A then (0:ℝ) else 4) ≤ 5*(e i + e (p i)) := by
    by_cases hi : i ∈ unmatched A
    · rw [if_pos hi,(hs i hi).2]
      linarith [(hs i hi).1]
    · rw [if_neg hi]
      exact hp i hi
  have h := sum_le_sum (s := univ) (fun i _ => hh i)
  have hg (i : ι) : (if i ∈ unmatched A then (0:ℝ) else 4) =
      if i ∉ unmatched A then 4 else 0 := by by_cases hi : i ∈ unmatched A <;> simp [hi]
  have hf : (univ.filter fun i => i ∉ unmatched A) = univ \ unmatched A := by ext; simp
  simp_rw [hg] at h
  rw [← sum_filter,hf,sum_const,nsmul_eq_mul,card_sdiff_of_subset (subset_univ _),
    card_univ,← mul_sum,sum_add_distrib,Equiv.sum_comp p e] at h
  have ht : 2 * ((Fintype.card ι - (unmatched A).card : ℕ):ℝ) ≤
      5*(2*(b:ℝ)+8) := by linarith
  exact_mod_cast ht

#print axioms pair_ratio
#print axioms charge_pairs

end ContactProofs.PaperA
