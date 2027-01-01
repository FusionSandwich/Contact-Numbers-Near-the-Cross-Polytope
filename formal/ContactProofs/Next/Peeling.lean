/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Next.Count
import ContactProofs.Next.Heavy
import ContactProofs.Next.Prereq.Block

/-! # Eleven §4, locating the two nonadjacent cubic vertices

On nine points, propagation after deleting one vertex of the central
block rules out a path with an endpoint. Only the five-vertex lower
bound for the heavy part is needed to exclude an isolated K₄. -/

open Classical Finset Matrix
noncomputable section
namespace ContactProofs.Next
open PaperA

variable {X S T U B : Points} {x y : E 4} {D : E 4 → Points}

private theorem propagate_erase {u : E 4 → ℝ} (hp : Propagates B u) (hz : u x = 0) :
    Propagates (B.erase x) u := by
  intro y hy hy0 z hz' hrest
  have hm : neighbors (B.erase x) y ⊆ neighbors B y := neighbors_mono (erase_subset _ _) _
  refine hp y (mem_of_mem_erase hy) hy0 z (hm hz') ?_
  intro w hw hne
  by_cases he : w = x
  · rwa [he]
  · exact hrest w (by rw [neighbors_erase]; exact mem_erase.mpr ⟨he,hw⟩) hne

/-- If deleting a block vertex leaves maximum degree two, no neighbour
of that vertex can become an endpoint. Two sampled zeros would determine
the entire kernel, of dimension at least three. -/
theorem no_endpoint (h : Deletions S U D) (hn : S.card = 9)
    (hx : x ∈ central S D)
    (hd : ∀ z ∈ (central S D).erase x, (neighbors ((central S D).erase x) z).card ≤ 2)
    (hy : y ∈ (central S D).erase x)
    (he : (neighbors ((central S D).erase x) y).card ≤ 1) : False := by
  let B := central S D
  let a : S := ⟨x, central_sub _ _ hx⟩
  let b : S := ⟨y, central_sub _ _ (mem_of_mem_erase hy)⟩
  let f : Bool → S := fun i => if i then a else b
  have ht := sample_bound (S := S) f (by
    intro u hk hz
    have h0 : atPoint u x = 0 := (atPoint_val u a).trans (hz true)
    have h1 : atPoint u y = 0 := (atPoint_val u b).trans (hz false)
    have hl := h.family.erase_linked hx
    have hp := propagate_erase (h.propagates hk) h0
    have hall : ∀ z ∈ B.erase x, atPoint u z = 0 := by
      by_cases hsize : 2 ≤ (B.erase x).card
      · obtain ⟨z,hz'⟩ := hl.has_neighbor hsize hy
        have h2 := hp y hy h1 z hz' (by
          intro w hw hne
          exact (hne (card_le_one.mp he w hw z hz')).elim)
        exact hp.two hl hd hy hz' h1 h2
      · intro z hz'
        rw [card_le_one.mp (by omega : (B.erase x).card ≤ 1) z hz' y hy]
        exact h1
    apply h.kernel_zero hk
    intro z hz'
    by_cases heq : z = x
    · rwa [heq]
    exact hall z (mem_erase.mpr ⟨heq,hz'⟩))
  have hl := nullity S
  rw [Fintype.card_bool] at ht
  omega

/-- Eleven §4. A connected block of maximum degree three cannot have all
its cubic vertices mutually adjacent unless the whole component is K₄. -/
theorem two_cubic (hs : Separated S) (hn : S.card = 9) (hr : Robust S)
    (hd : ∀ z ∈ S, (neighbors S z).card ≤ 3) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ dist x y = 1 ∧
      (neighbors S x).card = 3 ∧ (neighbors S y).card = 3 := by
  obtain ⟨U,D,h⟩ := hr.data hs
  let B := central S D
  have hB : B ⊆ S := central_sub _ _
  have hmax (z : E 4) (hz : z ∈ B) : (neighbors B z).card ≤ 3 :=
    (card_le_card (neighbors_mono hB z)).trans (hd z (hB hz))
  have heq (z : E 4) (hz : z ∈ B) (hc : 3 ≤ (neighbors B z).card) :
      neighbors B z = neighbors S z :=
    eq_of_subset_of_card_le (neighbors_mono hB z) ((hd _ (hB hz)).trans hc)
  by_contra hno
  have adj (a : E 4) (ha : a ∈ B) (hda : 3 ≤ (neighbors B a).card)
      (b : E 4) (hb : b ∈ B) (hdb : 3 ≤ (neighbors B b).card) (hne : a ≠ b) :
      1 < dist a b := by
    rcases (hs (hB ha) (hB hb) hne).eq_or_lt with he | he
    · have ha' := hmax a ha
      have hb' := hmax b hb
      exact (hno ⟨a,hB ha,b,hB hb,hne,he.symm,by rw [← heq a ha hda]; omega,
        by rw [← heq b hb hdb]; omega⟩).elim
    · exact he
  have step (a : E 4) (ha : a ∈ B) (hda : 3 ≤ (neighbors B a).card)
      (b : E 4) (hb : b ∈ neighbors B a) : 3 ≤ (neighbors B b).card := by
    have hdeg (z : E 4) (hz : z ∈ B.erase a) :
        (neighbors (B.erase a) z).card ≤ 2 := by
      obtain ⟨hne,hz⟩ := mem_erase.mp hz
      by_cases hc : 3 ≤ (neighbors B z).card
      · have := drop_edge ha (adj z hz hc a ha hda hne)
        have := hmax z hz
        omega
      · exact (card_le_card (neighbors_mono (erase_subset _ _) z)).trans (by omega)
    obtain ⟨hb',hab⟩ := neighbor_mem.mp hb
    have hne : b ≠ a := fun he => neighbor_self B a (he ▸ hb)
    have := drop_edge ha (show 1 < dist b a by rwa [dist_comm])
    by_contra! hn'
    exact no_endpoint h hn ha hdeg (mem_erase.mpr ⟨hne,hb'⟩) (by
      change (neighbors (B.erase a) b).card ≤ 1
      omega)
  obtain ⟨a,ha,hda⟩ := high_block_degree h (by omega)
  let C := insert a (neighbors B a)
  have sub : C ⊆ B := insert_subset ha (filter_subset _ _)
  have hc (z : E 4) (hz : z ∈ C) : 3 ≤ (neighbors B z).card := by
    rcases mem_insert.mp hz with rfl | h'
    · exact hda
    · exact step a ha hda z h'
  have hu : U ⊆ C := by
    by_contra hn'
    have hac : a ∈ C := mem_insert_self _ _
    obtain ⟨z,hz,hzc,w,hw,hwc,he⟩ := h.root.linked.2 C
      ⟨a,h.family.subset ha,hac⟩ hn'
    have he' : z ∈ neighbors B w := by
      rw [heq w (sub hwc) (hc w hwc)]
      exact neighbor_mem.mpr ⟨h.root.subset hz,by rwa [dist_comm]⟩
    have hdz := step w (sub hwc) (hc w hwc) z he'
    have hne : a ≠ z := fun heq => hzc (heq ▸ hac)
    have hz' := (neighbor_mem.mp he').1
    exact hzc (mem_insert_of_mem (neighbor_mem.mpr ⟨hz',adj a ha hda z hz' hdz hne⟩))
  have hl := five_in_eight hs (by omega) h.root
  have hh := card_le_card hu
  change U.card ≤ (insert a (neighbors B a)).card at hh
  rw [card_insert_of_notMem (neighbor_self B a)] at hh
  have := hmax a ha
  omega

/-- Deleting two nonadjacent cubic vertices costs exactly six edges. -/
theorem peel_two (hs : Separated S) (hn : S.card = 9) (hr : Robust S)
    (hd : ∀ z ∈ S, (neighbors S z).card ≤ 3) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ dist x y = 1 ∧
      (neighbors S x).card = 3 ∧ (neighbors S y).card = 3 ∧
      ((S.erase x).erase y).card = 7 ∧
      noncontacts S = noncontacts ((S.erase x).erase y) + 6 := by
  obtain ⟨x,hx,y,hy,hne,hxy,dx,dy⟩ := two_cubic hs hn hr hd
  have hym : y ∈ S.erase x := mem_erase.mpr ⟨(Ne.symm hne),hy⟩
  refine ⟨x,hx,y,hy,hne,hxy,dx,dy,by rw [card_erase_of_mem hym,card_erase_of_mem hx,hn],?_⟩
  rw [erase_cost hs hx,erase_cost (Values.sep_sub hs (erase_subset x S)) hym,
    keep_degree (by rwa [dist_comm] : dist y x = 1),dx,dy]

#print axioms two_cubic
#print axioms peel_two

end ContactProofs.Next
