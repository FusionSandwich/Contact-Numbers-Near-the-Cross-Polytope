/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.CoreUpper
import ContactProofs.PaperA.Missing

/-! # Equality for a one-point extension of a cross-polytope -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {X : Finset (E d)}

theorem one_core (hd : 1 ≤ d) (hX : Separated X) (hn : X.card = 2*d+1)
    (hc : ContainsCross X) :
    contacts X ≤ 2*d^2-d ∧ (contacts X = 2*d^2-d →
      ∃ s : Finset (Fin d), Congruent (insert (cap s) (cross d)) X) := by
  obtain ⟨f,hf⟩ := hc
  let S := (cross d).image f
  have hs : S.card = 2*d := (card_image_of_injective _ f.injective).trans (cross_card d)
  have hcut : (X \ S).card = 1 := by rw [card_sdiff_of_subset hf,hn,hs]; omega
  obtain ⟨x,hx⟩ := card_eq_one.mp hcut
  have hm : x ∈ X \ S := by rw [hx]; simp
  obtain ⟨hxx,hxs⟩ := mem_sdiff.mp hm
  have he : X = insert x S := by
    have h := union_sdiff_of_subset (show S ⊆ X from hf)
    rwa [hx,union_comm,singleton_union,eq_comm] at h
  have ht : ∀ z ∈ S, 1 ≤ dist x z :=
    fun z hz => hX hxx (hf hz) (fun h => hxs (h ▸ hz))
  obtain ⟨hl,hi⟩ := cross_degree_bound hd f x ht
  have hg : contacts X = 2*d*(d-1) + degree ((cross d).image f) x := by
    rw [he,contacts_insert hxs]
    exact congrArg (fun n => n + degree S x) ((contacts_isometry (cross d) f).trans (cross_contacts d))
  have h := core_plus_two hd
  refine ⟨by omega, fun hcount => ?_⟩
  obtain ⟨s,hcap⟩ := hi.mp (by omega)
  refine ⟨s,f,?_⟩
  rw [image_insert, ← hcap, f.apply_symm_apply]
  exact he.symm

theorem choose_one_offset (d : ℕ) :
    Nat.choose (2*d+1) 2 = 2*d^2+d := by
  rw [Nat.choose_two_right]
  have h : (2*d+1-1) = 2*d := by omega
  rw [h, show (2*d+1)*(2*d) = (2*d^2+d)*2 by ring]
  omega

theorem choose_two_offset (d : ℕ) :
    Nat.choose (2*d+2) 2 = 2*d^2+3*d+1 := by
  rw [show 2*d+2 = (2*d+1)+1 by omega,Nat.choose_succ_succ,Nat.choose_one_right]
  change 2*d+1 + Nat.choose (2*d+1) 2 = _
  rw [choose_one_offset]
  omega

#print axioms one_core
#print axioms choose_two_offset
end ContactProofs.PaperA
