/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Width

/-! # The small width bound for three outsiders in Lemma `j3:width` -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {X U : Finset (E d)} {x : E d}

/-- If at least d−1 points were outside U, the whole component would fit
on a small circle. Affine independence gives the opposite size bound. -/
theorem HeavyPart.first_width_three (h : HeavyPart X U) (hX : Separated X)
    (hd : 4 ≤ d) (hn : X.card = 2 * d + 3) : d + 5 ≤ U.card := by
  let W := X \ U
  have hw : W ⊆ X := sdiff_subset
  have hi : AffineIndependent ℝ (fun i : W => i.val) :=
    h.independent hX hw (x := 0) fun _ hz hm => ((mem_sdiff.mp hz).2 hm).elim
  have hh := affine_size hi
  have hc : W.card = X.card - U.card := card_sdiff_of_subset h.subset
  by_contra! he
  have hu := common_plane (by omega) (separated_subset hX hw) hi (by omega)
    (separated_subset hX h.subset) (fun _ hx _ hz => h.touches hX hx hz)
  omega

/-- When w = d−2, adjoining the chosen vertex to W gives d−1
independent points touched by all its contacts within U. -/
theorem HeavyPart.link_three (h : HeavyPart X U) (hX : Separated X)
    (hd : 4 ≤ d) (hn : X.card = 2 * d + 3) (hu : U.card = d + 5)
    (hx : x ∈ U) : degree U x ≤ 4 := by
  let W := X \ U
  have hw : insert x W ⊆ X := insert_subset (h.subset hx) sdiff_subset
  have hi : AffineIndependent ℝ (fun i : ↥(insert x W) => i.val) := by
    apply h.independent hX hw (x := x)
    intro z hz hm
    rcases mem_insert.mp hz with he | he
    · exact he
    · exact ((mem_sdiff.mp he).2 hm).elim
  have hc : d ≤ (insert x W).card + 1 := by
    have hnot : x ∉ W := fun h => (mem_sdiff.mp h).2 hx
    have ha : W.card = X.card - U.card := card_sdiff_of_subset h.subset
    rw [card_insert_of_notMem hnot]
    omega
  have hb : U.filter (fun y => dist x y = 1) ⊆ U := filter_subset _ _
  refine common_plane (by omega) (separated_subset hX hw) hi hc
    (separated_subset hX (hb.trans h.subset)) ?_
  intro y hy z hz
  rcases mem_insert.mp hz with he | he
  · rw [he,dist_comm]
    exact (mem_filter.mp hy).2
  · exact h.touches hX (hb hy) he


/-- If w=d−2, the common-circle bound inside the heavy component
would force at least d noncontacts per vertex. -/
theorem HeavyPart.width_three (h : HeavyPart X U) (hX : Separated X)
    (hd : 5 ≤ d) (hn : X.card = 2*d+3) (he : noncontacts X ≤ 4*d+1) :
    d+6 ≤ U.card := by
  have hlo := h.first_width_three hX (by omega) hn
  by_contra! ht
  have hu : U.card = d+5 := by omega
  have hs := separated_subset hX h.subset
  have hc : (∑ _x ∈ U, d) ≤ ∑ x ∈ U, (neighbors U x).card := by
    apply sum_le_sum
    intro x hx
    have hpart := degree_partition hs hx
    have hdeg := h.link_three hX (by omega) hn hu hx
    omega
  rw [sum_const,smul_eq_mul,degree_handshake hs,hu] at hc
  have he' := (noncontacts_mono h.subset).trans he
  nlinarith

#print axioms HeavyPart.width_three

end ContactProofs.PaperA
