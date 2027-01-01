/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Next.Setup
import ContactProofs.Next.Prereq.GraphDegrees
import ContactProofs.Next.Reflection
import ContactProofs.Values.Heavy

/-! # Eleven §4, degree bounds and the long-edge test -/

open Classical Finset Matrix
noncomputable section
namespace ContactProofs.Next
open PaperA

variable {X S U : Points} {x y : E 4}

theorem Bad.maxDeg (b : Bad X) (hx : x ∈ X) :
    (neighbors X x).card + 13 ≤ noncontacts X := by
  have h := b.ten _ (erase_subset x X) (by rw [card_erase_of_mem hx,b.size])
  have := erase_cost b.sep hx
  omega

theorem Bad.first (b : Bad X) :
    ∃ v ∈ X, noncontacts (X.erase v) = 13 := by
  by_contra! h
  have hm : ∀ x ∈ X, (neighbors X x).card + 14 ≤ noncontacts X := by
    intro x hx
    have := b.maxDeg hx
    have he := erase_cost b.sep hx
    have h' := h x hx
    omega
  have he := sum_le_sum hm
  rw [sum_add_distrib,degree_handshake b.sep,sum_const,sum_const,smul_eq_mul,
    smul_eq_mul,b.size] at he
  have := b.edges
  omega

theorem neighbors_mono (h : S ⊆ X) (x : E 4) : neighbors S x ⊆ neighbors X x :=
  filter_subset_filter _ h

theorem neighbors_erase (S : Points) (x y : E 4) :
    neighbors (S.erase x) y = (neighbors S y).erase x := by
  ext a
  simp only [neighbor_mem, mem_erase, and_assoc]

theorem drop_edge (hx : x ∈ S) (he : 1 < dist y x) :
    (neighbors (S.erase x) y).card + 1 = (neighbors S y).card := by
  have hm : x ∈ neighbors S y := neighbor_mem.mpr ⟨hx,he⟩
  have hp := card_pos.mpr ⟨x,hm⟩
  rw [neighbors_erase,card_erase_of_mem hm]
  omega

theorem keep_degree (h : dist y x = 1) :
    (neighbors (S.erase x) y).card = (neighbors S y).card := by
  have hn : x ∉ neighbors S y := fun hx => (neighbor_mem.mp hx).2.ne' h
  rw [neighbors_erase,erase_eq_of_notMem hn]

/-- Eleven §4. This union includes the two endpoints of the long edge. -/
theorem long_union (hs : Separated X) (hx : x ∈ X) (hy : y ∈ X)
    (hd : 2 < dist x y ^ 2) : X.card ≤ (neighbors X x ∪ neighbors X y).card + 4 := by
  let A := neighbors X x ∪ neighbors X y
  have ha : A ⊆ X := union_subset (filter_subset _ _) (filter_subset _ _)
  have he : 1 < dist x y := by nlinarith [dist_nonneg (x := x) (y := y)]
  have hxa : x ∈ A := mem_union_right _ (neighbor_mem.mpr ⟨hx,by rwa [dist_comm]⟩)
  have hya : y ∈ A := mem_union_left _ (neighbor_mem.mpr ⟨hy,he⟩)
  have bound : (X \ A).card ≤ 4 := by
    by_contra! hn
    apply hd.not_ge
    apply Values.common_bound (Values.sep_sub hs sdiff_subset) hn
    · intro z hz
      obtain ⟨hz,hm⟩ := mem_sdiff.mp hz
      exact (hs hx hz (fun h => hm (h ▸ hxa))).eq_or_lt.elim Eq.symm fun h =>
        (hm (mem_union_left _ (neighbor_mem.mpr ⟨hz,h⟩))).elim
    · intro z hz
      obtain ⟨hz,hm⟩ := mem_sdiff.mp hz
      exact (hs hy hz (fun h => hm (h ▸ hya))).eq_or_lt.elim Eq.symm fun h =>
        (hm (mem_union_right _ (neighbor_mem.mpr ⟨hz,h⟩))).elim
  rw [card_sdiff_of_subset ha] at bound
  change X.card ≤ A.card + 4
  omega

theorem Bad.long_mark (b : Bad X) (hx : x ∈ X) (hy : y ∈ X) (hd : 2 < dist x y ^ 2) :
    (neighbors X x).card = 4 ∨ (neighbors X y).card = 4 := by
  have := long_union b.sep hx hy hd
  have hu := card_union_le (neighbors X x) (neighbors X y)
  have hn := b.size
  have he := b.edges
  have ha := b.maxDeg hx
  have hb := b.maxDeg hy
  omega

theorem square_long (h : 1 < dist x y) : 1 < sqd x y := by
  unfold sqd
  nlinarith

theorem outside_degree_zero (hs : Separated S) (h : U ⊆ S)
    (he : noncontacts U = noncontacts S) (hx : x ∈ S) (hn : x ∉ U) :
    (neighbors S x).card = 0 := by
  have ht : U ⊆ S.erase x :=
    fun _ ha => mem_erase.mpr ⟨fun e => hn (e ▸ ha),h ha⟩
  have hm := noncontacts_mono ht
  have := erase_cost hs hx
  omega

/-- Equality of noncontact counts leaves all other vertices isolated. -/
theorem outside_touches (hs : Separated S) (h : U ⊆ S)
    (he : noncontacts U = noncontacts S) (hx : x ∈ S) (hn : x ∉ U)
    (hy : y ∈ S) (hne : x ≠ y) : dist x y = 1 := by
  rcases (hs hx hy hne).eq_or_lt with hd | hd
  · exact hd.symm
  have hp := card_pos.mpr (show (neighbors S x).Nonempty from
    ⟨y,neighbor_mem.mpr ⟨hy,hd⟩⟩)
  exact (hp.ne (outside_degree_zero hs h he hx hn).symm).elim

#print axioms Bad.first
#print axioms Bad.long_mark

end ContactProofs.Next
