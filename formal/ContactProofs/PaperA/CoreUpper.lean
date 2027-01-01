/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.CapCriterion
import ContactProofs.PaperA.ExceptionalCore

/-! # Two points outside a cross, including dimension four -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {X S : Finset (E d)}

theorem degree_isometry (f : E d ≃ᵢ E d) (S : Finset (E d)) (x : E d) :
    degree (S.image f) (f x) = degree S x := by
  rw [degree_sum, sum_image f.injective.injOn, degree_sum]
  simp only [f.isometry.dist_eq]

theorem Congruent.contacts_eq {T : Finset (E d)} (h : Congruent S T) :
    contacts T = contacts S := by
  obtain ⟨f,rfl⟩ := h
  exact contacts_isometry S f

theorem cross_degree_bound (hd : 1 ≤ d) (f : E d ≃ᵢ E d) (x : E d)
    (h : ∀ z ∈ (cross d).image f, 1 ≤ dist x z) :
    degree ((cross d).image f) x ≤ d ∧
      (degree ((cross d).image f) x = d ↔ ∃ s, f.symm x = cap s) := by
  have hs (z : E d) (hz : z ∈ cross d) : 1 ≤ dist (f.symm x) z := by
    rw [← f.isometry.dist_eq,f.apply_symm_apply]
    exact h _ (mem_image_of_mem _ hz)
  have he := degree_isometry f (cross d) (f.symm x)
  rw [f.apply_symm_apply] at he
  rw [he]
  exact cross_bound hd hs

theorem pair_gain {x y : E d}
    (hx : x ∈ X \ S) (hy : y ∈ X \ S) (hne : x ≠ y) (h : X = insert x (insert y S)) :
    contacts X = contacts S + degree S y +
      ((if dist x y = 1 then 1 else 0) + degree S x) := by
  have hnot : x ∉ insert y S := fun ht =>
    (mem_insert.mp ht).elim hne (mem_sdiff.mp hx).2
  rw [h,contacts_insert hnot,contacts_insert (mem_sdiff.mp hy).2,degree_insert (mem_sdiff.mp hy).2]

/-- At least 2d²+1 contacts force two touching caps. -/
theorem core_two_upper (hd : 1 ≤ d) (hX : Separated X) (hn : X.card = 2*d+2)
    (hc : ContainsCross X) : contacts X ≤ 2*d^2 + 1 ∧
      (2*d^2 < contacts X → Values.OddSquare d) := by
  obtain ⟨f,hf⟩ := hc
  let S := (cross d).image f
  have hs : S.card = 2*d := (card_image_of_injective _ f.injective).trans (cross_card d)
  have hcut : (X \ S).card = 2 := by rw [card_sdiff_of_subset hf,hn,hs]; omega
  obtain ⟨x,y,hxy,hpair⟩ := card_eq_two.mp hcut
  have hx : x ∈ X \ S := by simp [hpair]
  have hy : y ∈ X \ S := by simp [hpair]
  have h : X = insert x (insert y S) := by
    have e := union_sdiff_of_subset (show S ⊆ X from hf)
    rw [hpair] at e
    rw [← e,union_comm]
    ext z
    simp only [mem_union,mem_insert,mem_singleton]
    tauto
  have hdist (w : E d) (hw : w ∈ X \ S) (z : E d) (hz : z ∈ S) : 1 ≤ dist w z :=
    hX (mem_sdiff.mp hw).1 (hf hz) (fun h => (mem_sdiff.mp hw).2 (h ▸ hz))
  obtain ⟨hx',hxc⟩ := cross_degree_bound hd f x (hdist x hx)
  obtain ⟨hy',hyc⟩ := cross_degree_bound hd f y (hdist y hy)
  have he := pair_gain hx hy hxy h
  unfold S at he
  rw [contacts_isometry,cross_contacts] at he
  have hh := core_plus_two hd
  by_cases ht : dist x y = 1
  · rw [if_pos ht] at he
    refine ⟨by omega,fun hbig => ?_⟩
    obtain ⟨s,hs'⟩ := hxc.mp (by omega)
    obtain ⟨t,ht'⟩ := hyc.mp (by omega)
    have hst : dist (cap s) (cap t) = 1 := by
      rw [← hs',← ht',f.symm.isometry.dist_eq,ht]
    exact oddSquare_of_threshold hd ((cap_contact_iff hd s t).mp hst)
  · rw [if_neg ht] at he
    exact ⟨by omega,fun _ => by exfalso; omega⟩

theorem four_core {Y : Finset (E 4)} (hY : Separated Y) (hn : Y.card = 10)
    (hc : ContainsCross Y) : contacts Y ≤ 32 := by
  by_contra! h
  obtain ⟨m,hm,he⟩ := (core_two_upper (by decide) hY hn hc).2 h
  nlinarith

#print axioms core_two_upper
#print axioms four_core
end ContactProofs.PaperA
