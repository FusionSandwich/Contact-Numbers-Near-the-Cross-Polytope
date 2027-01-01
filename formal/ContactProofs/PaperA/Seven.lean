/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FiveCircle
import ContactProofs.PaperA.CommonLine
import ContactProofs.PaperA.OneDeletion

/-! # Seven points in dimension three, the small first-offset case -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {X U : Finset (E 3)}

theorem five_component (hX : Separated X) (hn : X.card = 7)
    (he : noncontacts X ≤ 5) (h : HeavyPart X U)
    (hmin : 4 ≤ U.card) (hc : U.card ≤ noncontacts U) : False := by
  let W := X \ U
  have hw : W ⊆ X := sdiff_subset
  have hi : AffineIndependent ℝ (fun i : W => i.val) :=
    h.independent hX hw (x := 0) (fun _ hz hm => ((mem_sdiff.mp hz).2 hm).elim)
  have hmax := (noncontacts_mono h.subset).trans he
  have hcard : W.card = X.card - U.card := card_sdiff_of_subset h.subset
  have hW : W.card = 2 := by
    by_contra hne
    have ht := common_line (by decide) hi (by omega) (B := U) (fun _ hx _ hy => h.touches hX hx hy)
    omega
  have hu : U.card = 5 := by omega
  have heu : noncontacts U = 5 := by omega
  obtain ⟨a,b,hab,hpair⟩ := card_eq_two.mp hW
  have ha : a ∈ W := by rw [hpair]; simp
  have hb : b ∈ W := by rw [hpair]; simp
  have hba : dist b a = 1 := by
    by_contra hne
    have hnot : b ∉ insert a U := fun hh => (mem_insert.mp hh).elim (Ne.symm hab) (mem_sdiff.mp hb).2
    have ht := insert_subset (hw hb) (insert_subset (hw ha) h.subset)
    have hi' := noncontacts_step hnot ⟨a,mem_insert_self _ _,hne⟩
    have hj := noncontacts_mono (subset_insert a U)
    have hk := noncontacts_mono ht
    omega
  obtain ⟨p,n,hs⟩ := SegmentSphere.make (U := U) (fun _ hx => h.touches hX hx hb)
    (fun _ hx => h.touches hX hx ha) hba
  have hl (x : E 3) (hx : x ∈ U) : degree U x ≤ 2 := by
    have hnot : x ∉ W := fun hh => (mem_sdiff.mp hh).2 hx
    have hsize : 3 ≤ (insert x W).card := by rw [card_insert_of_notMem hnot,hW]
    have hind := h.independent hX (insert_subset (h.subset hx) hw) (x := x) (by
      intro z hz hm
      exact (mem_insert.mp hz).resolve_right (fun hh => (mem_sdiff.mp hh).2 hm))
    apply common_line (by decide) hind hsize (B := U.filter (fun z => dist x z = 1))
    intro z hz y hy
    obtain ⟨hz,ht⟩ := mem_filter.mp hz
    rcases mem_insert.mp hy with rfl|hy
    · rwa [dist_comm]
    · exact h.touches hX hz hy
  have hu' := separated_subset hX h.subset
  have hlo : ∀ x ∈ U, 2 ≤ (neighbors U x).card := by
    intro x hx
    have hg := degree_partition hu' hx
    have hd := hl x hx
    omega
  have hsum : (∑ _x ∈ U, (2 : ℕ)) = ∑ x ∈ U, (neighbors U x).card := by
    rw [sum_const,smul_eq_mul,degree_handshake hu',hu,heu]
  apply hs.no_pentagon hu
  intro x hx
  have hm := (sum_eq_sum_iff_of_le hlo).mp hsum x hx
  have ht := degree_partition hu' hx
  omega

theorem upper_three_seven (hX : Separated X) (hn : X.card = 7) : contacts X ≤ 15 := by
  by_contra! hbig
  have he : noncontacts X ≤ 5 := by
    rw [noncontacts,hn,show Nat.choose 7 2 = 21 by decide]
    omega
  by_cases hp : Persists X
  · obtain ⟨U,hu,hmin,hc⟩ := first_small (by decide) hX hn hp
    exact five_component hX hn he hu hmin (by omega)
  · have hc := first_sphere (by decide) hX hn (by omega) hp
    exact hbig.not_ge (one_core (by decide) hX hn hc).1

#print axioms upper_three_seven
end ContactProofs.PaperA
