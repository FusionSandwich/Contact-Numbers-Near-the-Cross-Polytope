/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Energy

/-! # Counting eigenvalues with multiplicity in Lemma `lem:spectrum` -/

open Matrix Unitary Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Matrix ι ι ℝ}

/-- Diagonalize the shift in the eigenbasis of the *original* matrix. -/
theorem shift_diagonal (hs : W.IsHermitian) :
    1 - W = conjStarAlgAut ℝ _ hs.eigenvectorUnitary
      (diagonal fun i => 1 - hs.eigenvalues i) := by
  have hw : W = conjStarAlgAut ℝ _ hs.eigenvectorUnitary
      (diagonal hs.eigenvalues) := by
    simpa using hs.spectral_theorem
  rw [← diagonal_sub (fun _ : ι => (1 : ℝ)) hs.eigenvalues, diagonal_one,
    map_sub, map_one, ← hw]

/-- The spectral threshold for the semidefinite case, including equality. -/
theorem shift_psd_iff (hs : W.IsHermitian) :
    (1 - W).PosSemidef ↔ ∀ i, hs.eigenvalues i ≤ 1 := by
  rw [shift_diagonal hs]
  simp [isUnit_coe.posSemidef_star_right_conjugate_iff, posSemidef_diagonal_iff]

/-- The strict spectral threshold for a subcritical block. -/
theorem shift_pd_iff (hs : W.IsHermitian) :
    (1 - W).PosDef ↔ ∀ i, hs.eigenvalues i < 1 := by
  rw [shift_diagonal hs]
  simp [isUnit_coe.posDef_star_right_conjugate_iff, posDef_diagonal_iff]

/-- Kernel dimension equals the number of occurrences of one, including repeats. -/
theorem multiplicity_one (hs : W.IsHermitian) :
    Module.finrank ℝ (1 - W).mulVecLin.ker =
      (univ.filter fun i => hs.eigenvalues i = 1).card := by
  have hr : (1 - W).rank = (univ.filter fun i => ¬ hs.eigenvalues i = 1).card := by
    have hd : (1 - W).rank = (diagonal fun i => 1 - hs.eigenvalues i).rank := by
      rw [shift_diagonal hs, conjStarAlgAut_apply, ← coe_star]
      simp [-isUnit_iff_ne_zero, -coe_star, rank_diagonal]
    rw [hd, rank_diagonal, Fintype.card_subtype]
    apply congrArg Finset.card
    apply filter_congr
    intro i _
    exact not_congr (sub_eq_zero.trans eq_comm)
  have hn := LinearMap.finrank_range_add_finrank_ker (1 - W).mulVecLin
  rw [Module.finrank_pi] at hn
  change (1 - W).rank + _ = _ at hn
  rw [hr] at hn
  have he := card_filter_add_card_filter_not (s := (univ : Finset ι))
    (p := fun i => hs.eigenvalues i = 1)
  rw [card_univ] at he
  omega

private lemma eigen_pair (hs : W.IsHermitian) (i j : ι) :
    (⇑(hs.eigenvectorBasis i)) ⬝ᵥ ((1 - W) *ᵥ ⇑(hs.eigenvectorBasis j)) =
      if j = i then 1 - hs.eigenvalues j else 0 := by
  have h : (⇑(hs.eigenvectorBasis i)) ⬝ᵥ ⇑(hs.eigenvectorBasis j) =
      if j = i then (1 : ℝ) else 0 := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct] using
      (orthonormal_iff_ite.mp hs.eigenvectorBasis.orthonormal j i)
  rw [sub_mulVec, one_mulVec, hs.mulVec_eigenvectorBasis, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, h]
  split <;> simp

/-- Lemma `lem:spectrum`, first assertion. Two orthogonal eigenvectors above
one would provide two orthogonal negative directions for the shift. -/
theorem CenteredPSD.at_most_one (hc : CenteredPSD W) (hs : W.IsHermitian) :
    (univ.filter fun i => 1 < hs.eigenvalues i).card ≤ 1 := by
  rw [card_le_one]
  intro i hi j hj
  by_contra hne
  have neg (k : ι) (hk : 1 < hs.eigenvalues k) :
      energy W ⇑(hs.eigenvectorBasis k) < 0 := by
    rw [energy, eigen_pair hs, if_pos rfl]
    exact sub_neg.mpr hk
  have hj' := neg j (mem_filter.mp hj).2
  have hsum := hc.sum_eq_zero hs (neg i (mem_filter.mp hi).2) hj'.le
    (by rw [eigen_pair hs, if_neg (Ne.symm hne)])
  exact (not_lt_of_ge (hc _ hsum)) hj'

#print axioms multiplicity_one
#print axioms CenteredPSD.at_most_one

end ContactProofs.PaperA
