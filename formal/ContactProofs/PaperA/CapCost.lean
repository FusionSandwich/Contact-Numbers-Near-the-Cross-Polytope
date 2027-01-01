/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.CoreUpper
import ContactProofs.PaperA.ManyArithmetic
import ContactProofs.PaperA.Missing

/-! # The costs contributed by caps and by the core -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {C S X : Finset (E d)}

/-- Every nonedge inside the added cap set contributes its full cost. -/
theorem cost_independent (hdis : Disjoint S C) (hm : ∀ x ∈ C, misses S x = d)
    (hc : ∀ x ∈ C, ∀ y ∈ C, dist x y ≠ 1) :
    noncontacts (S ∪ C) = noncontacts S + C.card*d + C.card.choose 2 := by
  induction C using Finset.induction_on with
  | empty => simp
  | @insert x C hx ih =>
    have hxs : x ∉ S := fun h => disjoint_left.mp hdis h (mem_insert_self _ _)
    have hd : Disjoint S C := disjoint_left.mpr fun _ ha hb =>
      disjoint_left.mp hdis ha (mem_insert_of_mem hb)
    have hmiss : misses (S ∪ C) x = d + C.card := by
      have he : C.filter (fun y => dist x y ≠ 1) = C :=
        filter_eq_self.mpr fun y hy => hc x (mem_insert_self _ _) y (mem_insert_of_mem hy)
      unfold misses
      rw [filter_union,card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) hd),
        he]
      exact congrArg (fun n => n + C.card) (hm x (mem_insert_self _ _))
    have hstep := ih hd (fun _ h => hm _ (mem_insert_of_mem h))
      (fun _ h _ h' => hc _ (mem_insert_of_mem h) _ (mem_insert_of_mem h'))
    have hu : S ∪ insert x C = insert x (S ∪ C) := by
      ext z
      simp only [mem_insert,mem_union]
      tauto
    rw [hu,noncontacts_insert (by simp [hx,hxs]),hmiss,hstep,card_insert_of_notMem hx,
      Nat.choose_succ_succ,Nat.choose_one_right]
    ring

theorem core_cost (hd : 1 ≤ d) (f : E d ≃ᵢ E d) :
    noncontacts ((cross d).image f) = d := by
  have h : (2*d).choose 2 = 2*d*(d-1)+d := by simpa using many_choose hd 0
  rw [noncontacts,card_image_of_injective _ f.injective,cross_card,contacts_isometry,
    cross_contacts,h]
  omega

/-- If S is a displayed core, this is the set of all exterior caps. -/
def addedCaps (X S : Finset (E d)) := (X \ S).filter fun x => degree S x = d

theorem addedCaps_disjoint (X S : Finset (E d)) : Disjoint S (addedCaps X S) :=
  disjoint_left.mpr fun _ hs hc => (mem_sdiff.mp (mem_filter.mp hc).1).2 hs

theorem ext_degree (hd : 1 ≤ d) (hX : Separated X) (f : E d ≃ᵢ E d)
    (hf : (cross d).image f ⊆ X) {x : E d} (hx : x ∈ X \ (cross d).image f) :
    degree ((cross d).image f) x ≤ d ∧
      (degree ((cross d).image f) x = d ↔ ∃ s, f.symm x = cap s) := by
  refine cross_degree_bound hd f x (fun z hz => ?_)
  exact hX (mem_sdiff.mp hx).1 (hf hz) (fun h => (mem_sdiff.mp hx).2 (h ▸ hz))

/-- Nonintegral threshold makes the caps an independent set. -/
theorem addedCaps_cost (hd : 1 ≤ d) (ho : ¬ Values.OddSquare d)
    (hX : Separated X) (f : E d ≃ᵢ E d) (hf : (cross d).image f ⊆ X) :
    let S := (cross d).image f
    let C := addedCaps X S
    noncontacts (S ∪ C) = d + C.card*d + C.card.choose 2 := by
  let S := (cross d).image f
  let C := addedCaps X S
  have hs : S.card = 2*d := (card_image_of_injective _ f.injective).trans (cross_card d)
  have hm (x : E d) (hx : x ∈ C) : misses S x = d := by
    have he : degree S x = d := (mem_filter.mp hx).2
    have := degree_add_misses S x
    omega
  have hc (x : E d) (hx : x ∈ C) : ∃ s, f.symm x = cap s := by
    obtain ⟨h,h'⟩ := mem_filter.mp hx
    exact (ext_degree hd hX f hf h).2.mp h'
  have hn (x : E d) (hx : x ∈ C) (y : E d) (hy : y ∈ C) : dist x y ≠ 1 := by
    obtain ⟨s,hs'⟩ := hc x hx
    obtain ⟨t,ht'⟩ := hc y hy
    rw [← f.symm.isometry.dist_eq,hs',ht']
    exact no_cap_contact hd ho s t
  change noncontacts (S ∪ C) = d + C.card*d + C.card.choose 2
  rw [cost_independent (addedCaps_disjoint X S) hm hn,core_cost hd]

#print axioms cost_independent
#print axioms addedCaps_cost

end ContactProofs.PaperA
