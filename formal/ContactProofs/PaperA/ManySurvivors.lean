/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.CapCost
import ContactProofs.PaperA.Survivors

/-! # Exterior points surviving the nonintegral loss budget -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d j : ℕ} {X S C : Finset (E d)}

/-- The geometric content of the equality case of (many-cost). -/
def MissClique (S C T : Finset (E d)) : Prop :=
  AllTouch T ∧ (∀ x ∈ T, degree S x = d-1) ∧
    ∀ x ∈ T, ∀ y ∈ C, dist x y = 1

/-- Isolate the integer inequality so the subtraction at j=1 stays explicit. -/
theorem survivors_count {c n e t : ℕ}
    (hfit : 2*d+c ≤ 2*d+j) (hn : n = 2*d+j-(2*d+c))
    (h : n + (d+c*d+c.choose 2) + n*(d+1) ≤ t+e) (ht : t ≤ n)
    (he : e < (j+1)*d+j) :
    e = (j+1)*d+(j-1) ∧ (c = 1 ∨ c = 2) ∧ t+c = j := by
  have hj : n+c = j := by omega
  have heq : n*d+c*d = j*d := by rw [← Nat.add_mul,hj]
  have hbase : (j+1)*d+n+c.choose 2 ≤ e := by
    rw [Nat.add_mul,one_mul]
    rw [Nat.mul_add,Nat.mul_one] at h
    rw [Nat.add_mul,one_mul] at he
    omega
  have hp := cap_penalty c
  have hc : c.choose 2 < c := by omega
  have h' := hp.2 hc
  have h'' := hp.1
  rw [Nat.mul_add,Nat.mul_one] at h
  rw [Nat.add_mul,one_mul] at he ⊢
  omega

/-- If the loss is below j then every noncap is a one-axis miss.
They touch one another and all caps, of which there are one or two. -/
theorem many_survivors (hd : 1 ≤ d) (hn : X.card = 2*d+j) (hX : Separated X)
    (ho : ¬ Values.OddSquare d) (f : E d ≃ᵢ E d) (hf : (cross d).image f ⊆ X)
    (he : noncontacts X < (j+1)*d+j) :
    let S := (cross d).image f
    let C := addedCaps X S
    noncontacts X = (j+1)*d+(j-1) ∧ (C.card = 1 ∨ C.card = 2) ∧
      ∃ T ⊆ X \ (S ∪ C), T.card+C.card = j ∧ MissClique S C T := by
  let S := (cross d).image f
  let C := addedCaps X S
  have hs : S.card = 2*d := (card_image_of_injective _ f.injective).trans (cross_card d)
  have hdis : Disjoint S C := addedCaps_disjoint _ _
  have hsub : S ∪ C ⊆ X :=
    union_subset hf (fun _ hx => (mem_sdiff.mp (mem_filter.mp hx).1).1)
  have hsize : (S ∪ C).card = 2*d+C.card := by rw [card_union_of_disjoint hdis,hs]
  have hfit := card_le_card hsub
  rw [hsize,hn] at hfit
  have hp (x : E d) (hx : x ∈ X) (hu : x ∉ S ∪ C) : d+1 ≤ misses S x := by
    have hxs : x ∈ X \ S := mem_sdiff.mpr ⟨hx,fun h => hu (mem_union_left _ h)⟩
    have hl : degree S x ≤ d := (ext_degree hd hX f hf hxs).1
    have hh : degree S x ≠ d := fun h => hu (mem_union_right _ (mem_filter.mpr ⟨hxs,h⟩))
    have := degree_add_misses S x
    omega
  obtain ⟨T,ht,htouch,heq,hcount⟩ := outside_survivors hsub (d+1)
    (fun x hx hu => (hp x hx hu).trans (misses_mono subset_union_left x))
  have ht' := card_le_card ht
  rw [card_sdiff_of_subset hsub] at ht'
  have hcost : noncontacts (S ∪ C) = d+C.card*d+C.card.choose 2 := addedCaps_cost hd ho hX f hf
  rw [hcost] at hcount
  have hnum : X.card - (S ∪ C).card = 2*d+j-(2*d+C.card) := by rw [hn,hsize]
  obtain ⟨h1,h2,h3⟩ := survivors_count hfit hnum hcount ht' he
  refine ⟨h1,h2,T,ht,h3,htouch,?_,?_⟩
  · intro x hx
    obtain ⟨ha,hb⟩ := mem_sdiff.mp (ht hx)
    have hl := hp x ha hb
    have hh := heq x hx
    rw [misses_union hdis] at hh
    have := degree_add_misses S x
    change degree S x = d-1
    omega
  · intro x hx y hy
    obtain ⟨ha,hb⟩ := mem_sdiff.mp (ht hx)
    have hl := hp x ha hb
    have hh := heq x hx
    rw [misses_union hdis] at hh
    by_contra hn'
    have hpos : 0 < misses C x := card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,hn'⟩⟩
    omega

#print axioms survivors_count
#print axioms many_survivors

end ContactProofs.PaperA
