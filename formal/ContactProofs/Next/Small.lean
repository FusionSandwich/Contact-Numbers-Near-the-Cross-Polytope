/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Next.LongPair
import ContactProofs.Next.Budget

/-! # Eleven §4, the exclusion of four short marked vertices -/

open Classical Finset Matrix
noncomputable section
namespace ContactProofs.Next
open PaperA

variable {X S P Q : Points}

/-- Any seven-point sphere in the eleven-point budget has at most five
internal noncontacts, even before choosing a deletion. -/
theorem Bad.sphere_five (b : Bad X) (h : S ⊆ X) (hn : S.card = 7)
    (c : E 4) (hc : OnSphere S c) : noncontacts S ≤ 5 := by
  have he : S = sphereSlice X c := eq_of_subset_of_card_le (subset_slice hc h)
    ((Nat.le_of_lt_succ (b.no_eight c)).trans_eq hn.symm)
  have hs := Values.sep_sub b.sep h
  have ha := (hc.critical_bounds hs).1
  have ho : noncontacts S + (X.card - S.card) * 3 ≤ noncontacts X := by
    refine outside_budget h fun x hx hm => ?_
    have ho : dist x c ^ 2 ≠ 1/2 := fun hh => hm (he.symm ▸ mem_filter.mpr ⟨hx,hh⟩)
    exact le_trans (by omega) (misses_le hc hs ho)
  have := b.edges
  rw [b.size,hn] at ho
  omega

/-- A four-clique of short noncontacts cannot have three common contacts
inside an eleven-point counterexample. -/
theorem Bad.no_short_four (b : Bad X) (hp : P ⊆ X) (hn : P.card = 4)
    (hk : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → 1 < dist x y) (hl : ¬ LongEdge P)
    (hq : Q ⊆ X) (hm : Q.card = 3) (hc : ∀ x ∈ P, ∀ y ∈ Q, dist x y = 1) : False := by
  have hd : Disjoint P Q := disjoint_left.mpr fun z hz hz' => by
    have := hc z hz z hz'
    simp at this
  let S := P ∪ Q
  have h : S ⊆ X := union_subset hp hq
  have hs := Values.sep_sub b.sep h
  have hn' : S.card = 7 := by rw [card_union_of_disjoint hd,hn,hm]
  have hp' : P ⊆ S := subset_union_left
  by_cases hh : ∃ U, HeavyPart S U
  · obtain ⟨U,hu⟩ := hh
    have h4 := four_in_part hs hu (Subset.refl S) hn'.ge
    have ht := h4.trans (card_le_card (show S ∩ U ⊆ U from inter_subset_right))
    have hmeet : ∃ y ∈ U, y ∈ P := by
      by_contra! hn''
      have hsub : U ⊆ Q := fun y hy => (mem_union.mp (hu.subset hy)).resolve_left (hn'' y hy)
      have := card_le_card hsub
      omega
    have hsub : U ⊆ P := by
      by_contra no
      obtain ⟨x,hx,hxp,y,_,hy,he⟩ := hu.linked.2 P hmeet no
      have hxq := (mem_union.mp (hu.subset hx)).resolve_left hxp
      exact he.ne' (by rw [dist_comm]; exact hc y hy x hxq)
    have := card_le_card hsub
    obtain ⟨A,_,ha,_,_,⟨x,hx,y,hy,he⟩,_⟩ := four_long hs hn'.ge hu (by omega)
    exact hl ⟨x,hsub (ha hx),y,hsub (ha hy),he⟩
  · have hno : ∀ C ∈ components (N S), ¬ Supercritical (N S) C :=
      fun C hc hbig => hh ⟨_,C,hc,hbig,rfl⟩
    obtain ⟨c,hc'⟩ := common_sphere S hs (by omega)
      ((psd_iff_no_supercritical (N_hermitian S) (N_nonneg S hs)).mpr hno)
    have ht := (noncontacts_mono hp').trans (b.sphere_five h hn' c hc')
    have hz : contacts P = 0 := by
      have hf : P.offDiag.filter (fun p => dist p.1 p.2 = 1) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hmem
        obtain ⟨hm,hd⟩ := mem_filter.mp hmem
        obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp hm
        exact (hk _ ha _ hb hne).ne' hd
      simp [contacts,hf]
    rw [noncontacts,hz,hn,show Nat.choose 4 2 = 6 by decide] at ht
    omega

#print axioms Bad.no_short_four
end ContactProofs.Next
