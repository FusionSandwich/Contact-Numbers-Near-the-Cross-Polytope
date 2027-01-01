/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.RayleighBound
import ContactProofs.PaperA.PerronCrossing

/-! # The spectral radius bound in the quadratic range -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℝ}

/-- Scale by the ratio of the target radius to the largest eigenvalue.
A violation gives exactly the crossing excluded by the two row estimates. -/
theorem trimmed_radius (hc : CenteredPSD B) (hs : B.IsHermitian)
    (hb : ∀ i j, 0 ≤ B i j) (h0 : ∀ i, B i i = 0)
    {n r : ℝ} (hn : 0 < n) (hr : 0 ≤ r) (hL : 3 ≤ r^2)
    (hm : 99/100*n ≤ (Fintype.card ι : ℝ))
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hD : ∀ i, a i ≤ n/(13*r))
    (hdeg : (∑ i, a i) ≤ n*r^2)
    (hsp : ∀ i, ∃ S : Finset ι, (S.card:ℝ) ≤ a i ∧ ∀ j ∉ S, B i j = 0) :
    ∀ i, -(5/2*r) ≤ hs.eigenvalues i ∧ hs.eigenvalues i < 5/2*r := by
  have hp : 0 < r := by nlinarith
  have hbound (k : ι) : hs.eigenvalues k < 5/2*r := by
    by_contra! h
    obtain ⟨i,_,hi⟩ := exists_max_image (univ : Finset ι) hs.eigenvalues ⟨k,mem_univ _⟩
    let M := hs.eigenvalues i
    let t := (5/2*r)/M
    have hM : 5/2*r ≤ M := h.trans (hi k (mem_univ _))
    have hm' : 0 < M := lt_of_lt_of_le (by positivity) hM
    have ht : 0 ≤ t := by unfold t; positivity
    have ht1 : t ≤ 1 := (div_le_one hm').mpr hM
    have htm : t*M = 5/2*r := div_mul_cancel₀ _ hm'.ne'
    have hbt (i j : ι) : 0 ≤ (t • B) i j := mul_nonneg ht (hb i j)
    have hzt (i : ι) : (t • B) i i = 0 := by simp [h0]
    have hst : (t • B).IsHermitian := hs.smul (show IsSelfAdjoint t by simp [IsSelfAdjoint])
    have hsparse (i : ι) : (rowSums (t • B) i)^2 ≤ a i * rowSq (t • B) i := by
      obtain ⟨S,hs',hs''⟩ := hsp i
      have hsz (j : ι) (hj : j ∉ S) : (t • B) i j = 0 := by simp [hs'' j hj]
      exact (sparse_row _ i S hsz).trans (mul_le_mul_of_nonneg_right hs'
        (sum_nonneg fun j _ => sq_nonneg _))
    refine no_crossing (hc.scale ht ht1) hst hbt hzt hn hr hL hm a ha hD hdeg hsparse
      ⇑(hs.eigenvectorBasis i) (eigen_unit hs i) ?_ ?_
    · rw [smul_mulVec,hs.mulVec_eigenvectorBasis,smul_smul]
      change (t*M) • ⇑(hs.eigenvectorBasis i) = _
      rw [htm]
    · let v := rowSums (t • B)
      have hu : v ⬝ᵥ (B *ᵥ v) ≤ M*(v ⬝ᵥ v) :=
        real_rayleigh hs (fun j => hi j (mem_univ j)) v
      have he := mul_le_mul_of_nonneg_left hu ht
      rw [← mul_assoc,htm] at he
      rw [smul_mulVec,dotProduct_smul,smul_eq_mul]
      exact he
  exact fun i => ⟨negative_bound hs hb (fun j => (hbound j).le) i,hbound i⟩

#print axioms trimmed_radius

end ContactProofs.PaperA
