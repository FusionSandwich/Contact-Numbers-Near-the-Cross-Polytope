/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.ExceptionGraph
import ContactProofs.PaperA.GraphDegrees
import ContactProofs.PaperA.Width

/-! # Repeated exceptional deletions and the three missed points -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {X : Finset (E 5)} {x : E 5}

/-- A contact degree of at most eight ensures that deleting this vertex
leaves at most sixteen noncontacts. -/
theorem exception_erase_cost (hn : X.card = 13) (hX : Separated X)
    (he : noncontacts X ≤ 20) (hx : x ∈ X) (hd : degree X x ≤ 8) :
    noncontacts (X.erase x) ≤ 16 := by
  have hp := degree_partition hX hx
  rw [erase_cost hX hx] at he
  omega

theorem exception_erase_exists (hn : X.card = 13) (hX : Separated X)
    (he : noncontacts X ≤ 20) (hmin : 16 ≤ noncontacts X) :
    ∃ x ∈ X, noncontacts (X.erase x) ≤ 16 ∧ 3 ≤ (neighbors X x).card := by
  obtain ⟨x,hx,hm⟩ := exists_max_image X (fun u => (neighbors X u).card) (card_pos.mp (by omega))
  have hh : (∑ y ∈ X, (neighbors X y).card) ≤ ∑ _y ∈ X, (neighbors X x).card :=
    sum_le_sum fun u hu => hm u hu
  rw [degree_handshake hX,sum_const,smul_eq_mul,hn] at hh
  have hk := erase_cost hX hx
  exact ⟨x,hx,by omega,by omega⟩

theorem degree_delete (hx : x ∈ X) (y : E 5) :
    degree X y = (if dist y x = 1 then 1 else 0) + degree (X.erase x) y := by
  have h := degree_insert (notMem_erase x X) y
  rw [insert_erase hx] at h
  exact h

/-- A vertex missed by x has the same contact degree before and after
deleting x. After deleting another missed vertex its degree is again
even. Thus any two missed vertices are nonadjacent in the contact graph
as soon as one of them has contact degree eight. -/
theorem repeated_exception (hn : X.card = 13) (hX : Separated X)
    (he : noncontacts X ≤ 20)
    (hall : ∀ y ∈ X, noncontacts (X.erase y) ≤ 16 → Nonempty (ExceptionGraph (X.erase y)))
    (hx : x ∈ X) (G : ExceptionGraph (X.erase x))
    {u v : E 5} (hu : u ∈ X.erase x) (hv : v ∈ X.erase x)
    (hxu : dist x u ≠ 1) (hxv : dist x v ≠ 1)
    (hne : u ≠ v) (h8 : degree (X.erase x) u = 8) : dist u v ≠ 1 := by
  have hdu := degree_delete hx u
  have hdv := degree_delete hx v
  rw [dist_comm,if_neg hxu,h8] at hdu
  rw [dist_comm,if_neg hxv] at hdv
  have huX := mem_of_mem_erase hu
  obtain ⟨H⟩ := hall u huX (exception_erase_cost hn hX he huX (by omega))
  have ha := G.degree_cases hv
  have hb := H.degree_cases (mem_erase.mpr ⟨hne.symm,mem_of_mem_erase hv⟩)
  intro h
  have hd := degree_delete huX v
  rw [dist_comm,if_pos h] at hd
  omega

/-- At least three missed vertices would yield a triangle in the
noncontact graph of the first exceptional deletion. -/
theorem exceptional_deletions_impossible (hn : X.card = 13) (hX : Separated X)
    (he : noncontacts X ≤ 20) (hmin : 16 ≤ noncontacts X)
    (hall : ∀ y ∈ X, noncontacts (X.erase y) ≤ 16 → Nonempty (ExceptionGraph (X.erase y))) :
    False := by
  obtain ⟨x,hx,hs,ht⟩ := exception_erase_exists hn hX he hmin
  obtain ⟨G⟩ := hall x hx hs
  obtain ⟨T,hT,h3⟩ := exists_subset_card_eq ht
  obtain ⟨u,v,w,huv,huw,hvw,hT'⟩ := card_eq_three.mp h3
  have hu : u ∈ T := by simp [hT']
  have hv : v ∈ T := by simp [hT']
  have hw : w ∈ T := by simp [hT']
  have hm {a} (ha : a ∈ T) : a ∈ X.erase x ∧ dist x a ≠ 1 := by
    obtain ⟨haX,hd⟩ := neighbor_mem.mp (hT ha)
    exact ⟨mem_erase.mpr ⟨by intro h; rw [h,dist_self] at hd; norm_num at hd,haX⟩,hd.ne'⟩
  have hmiss {a b} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b)
      (h8 : degree (X.erase x) a = 8) : dist a b ≠ 1 :=
    repeated_exception hn hX he hall hx G (hm ha).1 (hm hb).1
      (hm ha).2 (hm hb).2 hab h8
  have bad {a b c} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T)
      (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (hd : degree (X.erase x) a = 8) : False := by
    have hh := hmiss ha hb hab hd
    have hb8 := G.other_eight (hm ha).1 (hm hb).1 hd hh
    exact (G.no_triangle (hm ha).1 (hm hb).1 (hm hc).1 hab hac hbc hh).elim
      (hmiss ha hc hac hd) (hmiss hb hc hbc hb8)
  rcases G.some_eight (hm hu).1 (hm hv).1 (hm hw).1 huv huw hvw with h|h|h
  · exact bad hu hv hw huv huw hvw h
  · exact bad hv hu hw huv.symm hvw huw h
  · exact bad hw hu hv huw.symm hvw.symm huv h

#print axioms exceptional_deletions_impossible

end ContactProofs.PaperA
