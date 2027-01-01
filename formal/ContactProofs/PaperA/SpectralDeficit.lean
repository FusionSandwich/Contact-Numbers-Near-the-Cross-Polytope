/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.ManyTrace
import ContactProofs.PaperA.Distance

/-! # The spectral deficit in the quadratic containment argument -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℝ}

/-- The projection estimate from (many-deficit), summed in the eigenbasis. -/
theorem spectral_deficit (hs : B.IsHermitian) (h0 : ∀ i, B i i = 0) :
    (∑ i, (1 - ∑ j, B i j ^ 2)) ≤
      2 * (Fintype.card ι : ℝ) - 4 * (Module.finrank ℝ (1-B).mulVecLin.ker : ℝ) := by
  have hz : (∑ i, hs.eigenvalues i) = 0 := by
    rw [← many_trace hs]
    simp [trace,h0]
  have hl (i : ι) : (if hs.eigenvalues i = 1 then (4 : ℝ) else 0) ≤
      1 + 2 * hs.eigenvalues i + hs.eigenvalues i ^ 2 := by
    split
    · rename_i h
      rw [h]
      norm_num
    · nlinarith [sq_nonneg (1 + hs.eigenvalues i)]
  have h := sum_le_sum (s := univ) (fun i _ => hl i)
  rw [← sum_filter,sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,← mul_sum,
    hz,sum_const,nsmul_eq_mul,card_univ] at h
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,many_square hs,multiplicity_one hs]
  linarith only [h]

/-- With m+q=2d+j and nullity at least m-d-2, the bound is 2q+8.
Only these numerical hypotheses are needed after congruence. -/
theorem many_deficit {d q : ℕ} (hs : B.IsHermitian) (h0 : ∀ i, B i i = 0)
    (hm : 2*d ≤ Fintype.card ι + q)
    (hk : Fintype.card ι - d - 2 ≤ Module.finrank ℝ (1-B).mulVecLin.ker) :
    (∑ i, (1 - ∑ j, B i j ^ 2)) ≤ 2 * (q : ℝ) + 8 := by
  refine (spectral_deficit hs h0).trans ?_
  have h : 2 * Fintype.card ι ≤
      2*q + 8 + 4 * Module.finrank ℝ (1-B).mulVecLin.ker := by omega
  rw [sub_le_iff_le_add]
  exact_mod_cast h

theorem noncontact_deficit {d q : ℕ} (Y : Finset (E d)) (hm : 2*d ≤ Y.card + q) :
    (∑ i, (1 - ∑ j, N Y i j ^ 2)) ≤ 2 * (q : ℝ) + 8 := by
  apply many_deficit (d := d) (N_hermitian Y) (N_diag Y)
  · rwa [Fintype.card_coe]
  · rw [Fintype.card_coe]
    exact nullity Y

#print axioms many_deficit
#print axioms noncontact_deficit

end ContactProofs.PaperA
