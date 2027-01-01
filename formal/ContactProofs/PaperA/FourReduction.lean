/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FourLinks
import ContactProofs.PaperA.Width
import ContactProofs.PaperA.Deletion

/-! # Width and cycle count for ten points in dimension four

Apply the block deletion count directly to the original ten points.
Equality leaves eight points with four contacts each on the perpendicular
sphere of a unit segment. -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {X U : Finset (E 4)}

theorem four_reduction (hX : Separated X) (hn : X.card = 10) (he : noncontacts X ≤ 12)
    (hp : Persists X) : ∃ U : Finset (E 4), RegularEight U ∧ ∃ p n, SegmentSphere U p n := by
  obtain ⟨U,D,h⟩ := (hp.robust (by omega)).data hX
  have hsize := h.root.first_width hX (by decide) hn
  have hc := cycle_chain 2 h hp (by omega)
  have hm := h.root.linked.cycle_mono h.family.subset h.family.nonempty
  have hux := noncontacts_mono h.root.subset
  have hu : U.card = 8 := by omega
  have heu : noncontacts U = 12 := by omega
  have hs := separated_subset hX h.root.subset
  have hdeg (x : E 4) (hx : x ∈ U) : degree U x ≤ 4 :=
    h.root.link_size hX (by decide) hn hu hx
  have hlow : ∀ x ∈ U, 3 ≤ (neighbors U x).card := by
    intro x hx
    have := degree_partition hs hx
    have := hdeg x hx
    omega
  have htot : (∑ _x ∈ U, (3 : ℕ)) = ∑ x ∈ U, (neighbors U x).card := by
    rw [sum_const,smul_eq_mul,degree_handshake hs,hu,heu]
  have hr : RegularEight U := by
    refine ⟨hu,heu,fun x hx => ?_⟩
    have hl := (sum_eq_sum_iff_of_le hlow).mp htot x hx
    have := degree_partition hs hx
    omega
  have hw : (X \ U).card = 2 := by rw [card_sdiff_of_subset h.root.subset,hn,hu]
  obtain ⟨a,b,hab,hw'⟩ := card_eq_two.mp hw
  have ha : a ∈ X \ U := by simp [hw']
  have hb : b ∈ X \ U := by simp [hw']
  have hba : dist b a = 1 := by
    by_contra hne
    have hnot : b ∉ insert a U := fun h => (mem_insert.mp h).elim (Ne.symm hab) (mem_sdiff.mp hb).2
    have ht : insert b (insert a U) ⊆ X :=
      insert_subset (mem_sdiff.mp hb).1 (insert_subset (mem_sdiff.mp ha).1 h.root.subset)
    have hi := noncontacts_step hnot ⟨a,mem_insert_self _ _,hne⟩
    have hj := noncontacts_mono (subset_insert a U)
    have hk := noncontacts_mono ht
    omega
  exact ⟨U,hr,SegmentSphere.make (fun _ hx => h.root.touches hX hx hb)
    (fun _ hx => h.root.touches hX hx ha) hba⟩

#print axioms four_reduction
end ContactProofs.PaperA
