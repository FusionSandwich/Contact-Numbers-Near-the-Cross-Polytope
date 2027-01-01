/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.PairChoice
import ContactProofs.PaperA.PairNeighborhood
import ContactProofs.PaperA.PairSupport
import ContactProofs.PaperA.PairKernel
import ContactProofs.PaperA.PairDirections
import ContactProofs.PaperA.PairReduction

/-! # Matched blocks and quadratic containment in Corollary `cor:j` -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

open Matrix

/-- The complete transformation, with the local form on the support
of the two transformed columns providing both norm tests. -/
theorem pair_transform : PairTransform := by
  intro j d hj hd X hn hX he hc
  let W := lowTrim X (j+2)
  let K := 15*(j+2)
  have hw : W ⊆ X := lowTrim_subset _ _
  have hW := separated_subset hX hw
  have hk : ∀ z ∈ W, (neighbors X z).card ≤ K := fun _ h => lowTrim_degree h
  have hd' : 4*K^2 ≤ d := by unfold K; nlinarith
  have hK : 3 ≤ K := by unfold K; omega
  have hstar : (K+1)^2+2 ≤ d := by nlinarith
  have hrow : ∀ i, rowSq (N W) i < 1 := low_row_norm hX hn he hc hw hk hstar
  obtain ⟨P,hfix,hpair⟩ :=
    matching_choice (N_symm W) (N_diag W) (N_nonneg W hW) hrow
  have htest (i : W) : rowSq P.T i ≤ 1 ∧
      0 ≤ energy P.T (plusVec i (P.p i) + P.T *ᵥ plusVec i (P.p i)) := by
    obtain ⟨S,hs,hsize,hm,haway⟩ := P.neighborhood hX hw hk hK hd' i
    exact P.local_tests i hs (many_local hX hn he hc (hs.trans hw) hsize) hm haway
  intro _ _ _
  refine ⟨P.T,P.p,P.T_hermitian,fun i => (P.T_zero i).1,P.nullity_le,
    fun i hi => ⟨(htest i).1,hfix i hi⟩,?_⟩
  intro i hi
  have ha := hpair i hi
  have hne : i ≠ P.p i := by
    intro hh
    rw [← hh,N_diag] at ha
    norm_num at ha
  exact ⟨ha,P.directions i hne (htest i).2⟩

/-- The strict budget and the quadratic dimension of the quadratic range. -/
theorem quadratic_containment : QuadraticContainment := quadratic_of_transform pair_transform

#print axioms pair_transform
#print axioms quadratic_containment

end ContactProofs.PaperA
