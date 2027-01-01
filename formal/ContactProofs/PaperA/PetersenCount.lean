/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.PetersenExterior
import ContactProofs.PaperA.FinalTrees

/-! # Missing edges after recovery of the unscaled Petersen block -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA.Petersen

open Matrix
open scoped RealInnerProductSpace
variable {d : ℕ} {D R X : Finset (E d)}

set_option maxRecDepth 4096 in
theorem adj_three : ∀ i : V, adjacent i i = false ∧
    (univ.filter fun j => adjacent i j = true).card = 3 := by
  decide +kernel

namespace Recovered
variable (H : Recovered D R)

include H in
theorem neighbour_count (x : D) : 3 ≤ (neighbors D x.val).card := by
  obtain ⟨i,rfl⟩ := H.points.surjective x
  let f := fun j => (H.points j).val
  have hi : Function.Injective f := fun _ _ e => H.points.injective (Subtype.ext e)
  let L := univ.filter fun j => adjacent i j = true
  have hs : L.image f ⊆ neighbors D (H.points i).val := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    have he := (mem_filter.mp hj).2
    have hn : i ≠ j := by
      intro h
      subst j
      rw [(adj_three i).1] at he
      contradiction
    refine neighbor_mem.mpr ⟨(H.points j).property,?_⟩
    have hh := H.gram i j
    simp only [M,A,Matrix.sub_apply,Matrix.one_apply,if_neg hn,Matrix.of_apply,
      if_pos he] at hh
    change 1 < dist (H.points i).val (H.points j).val
    nlinarith only [hh,dist_nonneg (x := (H.points i).val) (y := (H.points j).val)]
  have ht := card_le_card hs
  rwa [card_image_of_injective _ hi,show L.card = 3 from (adj_three i).2] at ht

include H in
theorem order_D : D.card = 10 := by
  have h := Fintype.card_congr H.points
  simpa [V] using h.symm

include H in
theorem edges_D (hs : Separated D) : 15 ≤ noncontacts D := by
  have hh : (∑ _x ∈ D, (3:ℕ)) ≤ ∑ x ∈ D, (neighbors D x).card :=
    sum_le_sum fun x hx => H.neighbour_count ⟨x,hx⟩
  rw [degree_handshake hs,sum_const,smul_eq_mul,H.order_D] at hh
  omega

include H in
theorem five_misses {x : E d} (hx : ∀ t ∈ D ∪ R, 1 ≤ dist x t) :
    5 ≤ misses (D ∪ R) x := by
  obtain ⟨h,hr,hn,hne,he,hR⟩ := H.two_blocks hx
  have hf : Function.Injective (fun i => (H.points i).val) :=
    fun _ _ e => H.points.injective (Subtype.ext e)
  have hs : (supp h).image (fun i => (H.points i).val) ⊆
      D.filter (fun y => dist x y ≠ 1) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    refine mem_filter.mpr ⟨(H.points i).property,?_⟩
    intro he'
    have hp := mem_supp.mp hi
    rw [he,he',one_pow,sub_self] at hp
    exact lt_irrefl _ hp
  have hm := card_le_card hs
  rw [card_image_of_injective _ hf] at hm
  change (supp h).card ≤ misses D x at hm
  have ht := (support_test hr hn hne).1
  have hd : Disjoint D R := by
    refine disjoint_left.mpr fun z hz hz' => ?_
    have h' := H.cross z hz z hz'
    simpa using h'
  rw [misses_union hd]
  omega

include H in
theorem impossible (hd : d = 6 ∨ d = 7) (hn : X.card = 2*d+3)
    (hX : Separated X) (hs : D ∪ R ⊆ X) (hb : noncontacts X ≤ 4*d+1) : False := by
  have hdis : Disjoint D R := by
    refine disjoint_left.mpr fun z hz hz' => ?_
    have h' := H.cross z hz z hz'
    simpa using h'
  have hD := H.edges_D (separated_subset hX (subset_union_left.trans hs))
  have hR := H.edge_left (by omega)
  have hm := noncontacts_union_sum hdis
  have ht := outside_budget hs (k := 5) (fun x hx h => H.five_misses
    (fun t ht => hX hx (hs ht) (fun e => h (e ▸ ht))))
  rw [card_union_of_disjoint hdis,H.order_D] at ht
  have := H.size
  omega

end Recovered
#print axioms Recovered.edges_D
#print axioms Recovered.five_misses
#print axioms Recovered.impossible

end ContactProofs.PaperA.Petersen
