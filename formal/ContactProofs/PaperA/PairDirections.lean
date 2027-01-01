/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.PairProduct
import ContactProofs.PaperA.PairNorm

/-! # Comparison of the sum and difference directions -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA.Pairing

open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
variable (P : Pairing A)

theorem direction_compare (k i : ι) :
    (1+P.w i)*(P.T k i-P.T k (P.p i))^2 ≤
    (1-P.w i)*(P.T k i+P.T k (P.p i))^2 := by
  simp only [P.T_entry,P.a_mate,P.b_mate,P.inv]
  exact pair_compare (P.nn _ _) (P.lt i) (P.Q_nonneg k i) (P.Q_nonneg k (P.p i))

theorem pair_sum (i j : ι) :
    rowSq P.T i + rowSq P.T j =
      (∑ k, (P.T k i+P.T k j)^2)/2 + (∑ k, (P.T k i-P.T k j)^2)/2 := by
  rw [rowSq,rowSq,← sum_add_distrib,sum_div,sum_div,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  have hi : P.T k i = P.T i k := by simpa using P.T_hermitian.apply i k
  have hj : P.T k j = P.T j k := by simpa using P.T_hermitian.apply j k
  rw [hi,hj]
  ring

/-- Contributions of both endpoints of the matched edge to (many-deficit). -/
theorem directions (i : ι) (hne : i ≠ P.p i)
    (he : 0 ≤ energy P.T (plusVec i (P.p i) + P.T *ᵥ plusVec i (P.p i))) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧
      (1+A i (P.p i))*b ≤ (1-A i (P.p i))*a ∧ rowSq P.T i + rowSq P.T (P.p i) = a+b := by
  have h := plus_norm P.T_hermitian P.T_nonneg (fun k => (P.T_zero k).1)
    hne (P.T_zero i).2 he
  refine ⟨_,_,?_,?_,?_,?_,P.pair_sum i (P.p i)⟩
  · exact div_nonneg (sum_nonneg fun k _ => sq_nonneg _) (by norm_num)
  · linarith only [h]
  · exact div_nonneg (sum_nonneg fun k _ => sq_nonneg _) (by norm_num)
  · rw [← mul_div_assoc,← mul_div_assoc,mul_sum,mul_sum]
    exact div_le_div_of_nonneg_right (sum_le_sum fun k _ => P.direction_compare k i)
      (by norm_num)

#print axioms directions

end ContactProofs.PaperA.Pairing
