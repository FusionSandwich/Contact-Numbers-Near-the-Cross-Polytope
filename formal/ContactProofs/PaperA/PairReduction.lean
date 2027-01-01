/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.LowTrim
import ContactProofs.PaperA.MatchedCost
import ContactProofs.PaperA.ManyStatements

/-! # Quadratic containment from the matched-block change of variables -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

/-- The data still required from C=(I−A₀)^(-1/2) in the disjoint-pairs
argument. The deficit of each transformed row is 1 minus its square sum.
The last line gives the plus and minus directions on the block of i. -/
def PairTransform : Prop :=
  ∀ j d : ℕ, 1 ≤ j → 900*(j+2)^2 ≤ d → ∀ X : Finset (E d),
    X.card = 2*d+j → Separated X → noncontacts X < (j+2)*(d-1) → ¬ ContainsCross X →
    let W := lowTrim X (j+2)
    let A := N W
    ∀ (_ : ∀ v, rowSq A v ≤ 1),
    ∃ (T : Matrix W W ℝ) (p : Equiv.Perm W),
      T.IsHermitian ∧ (∀ i, T i i = 0) ∧
      Module.finrank ℝ (1-A).mulVecLin.ker ≤ Module.finrank ℝ (1-T).mulVecLin.ker ∧
      (∀ i ∈ unmatched A, rowSq T i ≤ 1 ∧ p i = i) ∧
      ∀ i ∉ unmatched A, 1/2 < A i (p i)^2 ∧
        ∃ a b : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧
          (1+A i (p i))*b ≤ (1-A i (p i))*a ∧ rowSq T i + rowSq T (p i) = a+b

/-- Equation (many-deficit) bounds the number of matched vertices.
This version counts the endpoints, so no parity assumption is needed. -/
theorem matched_bound {d b : ℕ} (W : Finset (E d)) (hW : Separated W)
    (hm : 2*d ≤ W.card+b) (T : Matrix W W ℝ) (p : Equiv.Perm W)
    (hs : T.IsHermitian) (h0 : ∀ i, T i i = 0)
    (hk : Module.finrank ℝ (1-N W).mulVecLin.ker ≤ Module.finrank ℝ (1-T).mulVecLin.ker)
    (hu : ∀ i ∈ unmatched (N W), rowSq T i ≤ 1 ∧ p i = i)
    (hp : ∀ i ∉ unmatched (N W), 1/2 < N W i (p i)^2 ∧
        ∃ a c : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ c ∧
          (1+N W i (p i))*c ≤ (1-N W i (p i))*a ∧ rowSq T i + rowSq T (p i) = a+c) :
    2*(W.card - (unmatched (N W)).card) ≤ 5*(2*b+8) := by
  have he : (∑ i, (1-rowSq T i)) ≤ 2*(b:ℝ)+8 := by
    apply many_deficit (d := d) hs h0
    · rwa [Fintype.card_coe]
    · rw [Fintype.card_coe]
      exact (nullity W).trans hk
  rw [← Fintype.card_coe W]
  refine charge_pairs (N W) (fun i => 1-rowSq T i) p he
    (fun i h => ⟨sub_nonneg.mpr (hu i h).1,(hu i h).2⟩) ?_
  intro i hi
  obtain ⟨hh,a,c,ha,ha',hc,hac,ht⟩ := hp i hi
  have h := pair_ratio (N_nonneg W hW i (p i)) hh ha ha' hc hac
  linarith only [h,ht]

theorem quadratic_of_transform (htransform : PairTransform) : QuadraticContainment := by
  intro j d hj hd X hn hX he
  by_contra hc
  let W := lowTrim X (j+2)
  let b := (X \ W).card
  have hw : W ⊆ X := lowTrim_subset _ _
  have hW : Separated W := separated_subset hX hw
  have hsize : W.card + b = X.card := by
    unfold b
    rw [card_sdiff_of_subset hw]
    have := card_le_card hw
    omega
  obtain ⟨hb,ha,hun⟩ := low_unmatched hX hj hn hd he hc
  obtain ⟨T,p,hs,h0,hk,hu,hp⟩ := htransform j d hj hd X hn hX he hc ha
  have hm := matched_bound W hW (b := b) (by omega) T p hs h0 hk hu hp
  change 15*b ≤ X.card at hb
  change (unmatched (N W)).card < 348*(j+2)^2 + 3*(2*b+8) at hun
  have hl : 9 ≤ (j+2)^2 := by nlinarith
  omega

#print axioms matched_bound
#print axioms quadratic_of_transform

end ContactProofs.PaperA
