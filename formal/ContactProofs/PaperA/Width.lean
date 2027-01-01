/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Locus
import ContactProofs.PaperA.IndependentSide
import ContactProofs.PaperA.GraphDegrees
import ContactProofs.PaperA.Budget

/-! # The width estimate in Theorem `th:contain` -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {X U : Finset (E d)} {x : E d}

/-- The contact degree and noncontact degree count all the other vertices. -/
theorem degree_partition (hu : Separated U) (hx : x ∈ U) :
    degree U x + (neighbors U x).card = U.card - 1 := by
  have h : (U.erase x).filter (fun y => dist x y = 1) = U.filter fun y => dist x y = 1 := by
    ext y
    rw [mem_filter, mem_filter, mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩, fun h =>
      ⟨⟨fun he => by rw [he, dist_self] at h; norm_num at h, h.1⟩, h.2⟩⟩
  have k : (U.erase x).filter (fun y => ¬ dist x y = 1) = neighbors U x := by
    ext y
    rw [mem_filter, mem_erase, neighbor_mem]
    constructor
    · rintro ⟨⟨hne,hy⟩,hn⟩
      exact ⟨hy, lt_of_le_of_ne (hu hx hy (Ne.symm hne)) (Ne.symm hn)⟩
    · rintro ⟨hy,he⟩
      exact ⟨⟨fun h => by rw [h,dist_self] at he; norm_num at he,hy⟩,he.ne'⟩
  have he := card_filter_add_card_filter_not (s := U.erase x) (fun y => dist x y = 1)
  rw [h,k,card_erase_of_mem hx] at he
  exact he

/-- If at least d−1 points were outside U, the whole component would fit
on a small circle. Affine independence gives the opposite size bound. -/
theorem HeavyPart.first_width (h : HeavyPart X U) (hX : Separated X)
    (hd : 4 ≤ d) (hn : X.card = 2 * d + 2) : d + 4 ≤ U.card := by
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
theorem HeavyPart.link_size (h : HeavyPart X U) (hX : Separated X)
    (hd : 4 ≤ d) (hn : X.card = 2 * d + 2) (hu : U.card = d + 4)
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

/-- The width bound w ≤ d−3, equivalently |U| ≥ d+5. -/
theorem HeavyPart.width (h : HeavyPart X U) (hX : Separated X)
    (hd : 5 ≤ d) (hn : X.card = 2 * d + 2) (he : noncontacts X ≤ 3 * d + 1) :
    d + 5 ≤ U.card := by
  have hlo := h.first_width hX (by omega) hn
  by_contra! ht
  have hu : U.card = d + 4 := by omega
  have hs := separated_subset hX h.subset
  have hc : (∑ _x ∈ U, (d - 1)) ≤ ∑ x ∈ U, (neighbors U x).card := by
    apply sum_le_sum
    intro x hx
    have hpart := degree_partition hs hx
    have hdeg := h.link_size hX (by omega) hn hu hx
    omega
  rw [sum_const, smul_eq_mul, degree_handshake hs, hu] at hc
  have he' := (noncontacts_mono h.subset).trans he
  have hnum : 6 * d + 2 < (d + 4) * (d - 1) := by
    have hm : 4 ≤ d - 1 := by omega
    have hn' : d - 1 + 1 = d := by omega
    nlinarith only [hd, hm, hn', Nat.mul_le_mul_right (d - 1) hd]
  omega

#print axioms HeavyPart.first_width
#print axioms HeavyPart.link_size
#print axioms HeavyPart.width

end ContactProofs.PaperA
