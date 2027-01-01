/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Next.Small
import ContactProofs.Next.Density
import ContactProofs.Next.Count

/-! # Eleven §4, the marked vertices and the four deletions -/

open Classical Finset
noncomputable section
namespace ContactProofs.Next
open PaperA

variable {X S T U P : Points} {x y v u : E 4}

theorem Bad.clique (b : Bad X) (h9 : NineBound X) (hx : x ∈ X) (hy : y ∈ X) (hne : x ≠ y)
    (mx : Mark X x) (my : Mark X y) : 1 < dist x y := by
  rcases (b.sep hx hy hne).eq_or_lt with he | he
  · have hy' : y ∈ X.erase x := mem_erase.mpr ⟨(Ne.symm hne),hy⟩
    have hn := h9 _ ((erase_subset y (X.erase x)).trans (erase_subset x X))
      (by rw [card_erase_of_mem hy',card_erase_of_mem hx,b.size])
    have hh := b.edges
    rw [erase_cost b.sep hx,erase_cost (Values.sep_sub b.sep (erase_subset x X)) hy',
      keep_degree (by rw [dist_comm]; exact he.symm : dist y x = 1)] at hh
    unfold Mark at mx my
    omega
  · exact he

set_option maxHeartbeats 600000 in
/-- Four marks have at least three common contacts and no long edge. -/
theorem Bad.no_four (b : Bad X) (h9 : NineBound X) (hp : P ⊆ X) (hn : P.card = 4)
    (hm : ∀ x ∈ P, Mark X x) : False := by
  have hc (x : E 4) (hx : x ∈ P) (y : E 4) (hy : y ∈ P) (hne : x ≠ y) :
      1 < dist x y := b.clique h9 (hp hx) (hp hy) hne (hm _ hx) (hm _ hy)
  have hsub (x : E 4) (hx : x ∈ P) : P.erase x ⊆ neighbors X x := by
    intro y hy
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    exact neighbor_mem.mpr ⟨hp hy,hc x hx y hy (Ne.symm hne)⟩
  let A := fun x => neighbors X x \ P
  have ha (x : E 4) (hx : x ∈ P) : (A x).card ≤ 1 := by
    have hi : A x ⊆ neighbors X x \ P.erase x := by
      intro y hy
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,fun h =>
        (mem_sdiff.mp hy).2 (mem_of_mem_erase h)⟩
    have ht := card_le_card hi
    rw [card_sdiff_of_subset (hsub x hx),card_erase_of_mem hx,hn,show
      (neighbors X x).card = 4 from hm x hx] at ht
    exact ht
  have hl : ¬ LongEdge P := by
    rintro ⟨x,hx,y,hy,hd⟩
    have hu := long_union b.sep (hp hx) (hp hy) hd
    have ht (a : E 4) : neighbors X a ⊆ P ∪ A a := by
      intro z hz
      by_cases h : z ∈ P
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hz,h⟩)
    have hm' : neighbors X x ∪ neighbors X y ⊆ P ∪ (A x ∪ A y) := by
      intro z hz
      rcases mem_union.mp hz with h | h
      · exact (union_subset_union (Subset.refl P) subset_union_left) (ht x h)
      · exact (union_subset_union (Subset.refl P) subset_union_right) (ht y h)
    have h1 := (card_le_card hm').trans (card_union_le _ _)
    have h2 := card_union_le (A x) (A y)
    have h3 := ha _ hx
    have h4 := ha _ hy
    have := b.size
    omega
  let F := P.biUnion A
  have hf : F.card ≤ 4 := by
    calc
      F.card ≤ ∑ x ∈ P, (A x).card := by apply card_biUnion_le
      _ ≤ ∑ _x ∈ P, 1 := sum_le_sum ha
      _ = 4 := by simp [hn]
  have hsize : 3 ≤ (X \ (P ∪ F)).card := by
    have hsub : P ∪ F ⊆ X := by
      refine union_subset hp ?_
      intro z hz
      obtain ⟨a,_,ha⟩ := mem_biUnion.mp hz
      exact (neighbor_mem.mp (mem_sdiff.mp ha).1).1
    rw [card_sdiff_of_subset hsub,b.size]
    have := card_union_le P F
    omega
  obtain ⟨Q,hq,h3⟩ := exists_subset_card_eq hsize
  apply b.no_short_four hp hn hc hl (hq.trans sdiff_subset) h3
  intro x hx y hy
  obtain ⟨hy,hy'⟩ := mem_sdiff.mp (hq hy)
  have hn : y ∉ P := fun h => hy' (mem_union_left _ h)
  have hne : x ≠ y := fun h => hn (h ▸ hx)
  rcases (b.sep (hp hx) hy hne).eq_or_lt with he | he
  · exact he.symm
  exact (hy' (mem_union_right _ (mem_biUnion.mpr
    ⟨x,hx,mem_sdiff.mpr ⟨neighbor_mem.mpr ⟨hy,he⟩,hn⟩⟩))).elim

theorem Bad.degree_ten (b : Bad X) (h9 : NineBound X) (h : S ⊆ X) (hn : S.card = 10)
    (hk : noncontacts S = 13) (hx : x ∈ S) : (neighbors S x).card ≤ 3 := by
  have hh := h9 _ ((erase_subset x S).trans h) (by rw [card_erase_of_mem hx,hn])
  have := erase_cost (Values.sep_sub b.sep h) hx
  omega

/-- The set on seven points and the first two deletions. -/
structure Terminal (X : Points) (v u : E 4) (T : Points) : Prop where
  first : v ∈ X
  second : u ∈ X.erase v
  cost : noncontacts (X.erase v) = 13
  sub : T ⊆ (X.erase v).erase u
  size : T.card = 7
  budget : noncontacts T = 4
  priority : ∀ z ∈ T, Mark X z → Mark X v ∧ Mark X u
  unique : ∀ z ∈ T, ∀ w ∈ T, Mark X z → Mark X w → z = w

theorem Terminal.subset (h : Terminal X v u T) : T ⊆ X :=
  h.sub.trans ((erase_subset _ _).trans (erase_subset _ _))

#print axioms Bad.clique
#print axioms Bad.no_four
#print axioms Bad.degree_ten
end ContactProofs.Next
