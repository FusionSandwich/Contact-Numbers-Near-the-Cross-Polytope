/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FourLinks

/-! # Finding a contact path inside every four-point link -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {U : Finset (E 4)} {p : E 4 → E 4} {n x : E 4}

set_option maxHeartbeats 1600000 in
set_option maxHeartbeats 1600000 in
theorem RegularEight.path (R : RegularEight U) (H : SegmentSphere U p n) (hx : x ∈ U) :
    ∃ u v w z : E 4, link4 U x = {u,v,w,z} ∧
      dist u v = 1 ∧ dist v w = 1 ∧ dist w z = 1 ∧
      dist u w ^ 2 = 5/2 ∧ dist v z ^ 2 = 5/2 ∧ dist u z ^ 2 = 9/4 := by
  let L := link4 U x
  have hn : L.card = 4 := R.regular _ hx
  obtain ⟨v,hv,hdeg⟩ := R.two_in_link H hx
  have hmax := H.common_le hx (link_sub U x hv) (link_ne hv)
  rw [← link_inter] at hmax
  change (link4 L v).card ≤ 2 at hmax
  change 2 ≤ (link4 L v).card at hdeg
  obtain ⟨s,t,hst,he⟩ := card_eq_two.mp (le_antisymm hmax hdeg)
  have hs : s ∈ link4 L v := by simp [he]
  have ht : t ∈ link4 L v := by simp [he]
  have hvs := link_ne hs
  have hvt := link_ne ht
  obtain ⟨hsl,h₁⟩ := link_mem.mp hs
  obtain ⟨htl,h₂⟩ := link_mem.mp ht
  have hd := (H.two_step hx hv hsl htl hst h₁ h₂).2
  have hsub : ({v,s,t} : Finset (E 4)) ⊆ L :=
    insert_subset hv (insert_subset hsl (singleton_subset_iff.mpr htl))
  have h3 : ({v,s,t} : Finset (E 4)).card = 3 :=
    card_eq_three.mpr ⟨v,s,t,hvs,hvt,hst,rfl⟩
  have hrem : (L \ {v,s,t}).card = 1 := by rw [card_sdiff_of_subset hsub,hn,h3]
  obtain ⟨z,hz⟩ := card_eq_one.mp hrem
  have hzm : z ∈ L \ {v,s,t} := by rw [hz]; simp
  obtain ⟨hzL,hz'⟩ := mem_sdiff.mp hzm
  simp only [mem_insert,mem_singleton,not_or] at hz'
  obtain ⟨hzv,hzs,hzt⟩ := hz'
  have hfull : L = {v,s,t} ∪ {z} := by rw [← hz,union_sdiff_of_subset hsub]
  have hvz : dist z v ≠ 1 := by
    intro h
    have h' : z ∈ link4 L v := link_mem.mpr ⟨hzL,by rwa [dist_comm]⟩
    simp [he,hzs,hzt] at h'
  have hside : dist s z = 1 ∨ dist t z = 1 := by
    by_contra! h
    have hmiss : misses {v,s,t} z = 3 := by
      have he' : ({v,s,t} : Finset (E 4)).filter (fun y => dist z y ≠ 1) = {v,s,t} := by
        apply filter_eq_self.mpr
        intro y hy
        simp only [mem_insert,mem_singleton] at hy
        rcases hy with rfl|rfl|rfl
        · exact hvz
        · rw [dist_comm]; exact h.1
        · rw [dist_comm]; exact h.2
      rw [misses,he',h3]
    have hcost : 1 ≤ noncontacts {v,s,t} := by
      have hstep := noncontacts_step (S := {t}) (x := s) (by simp [hst])
        ⟨t,by simp,fun e => by rw [e] at hd; norm_num at hd⟩
      have hm := noncontacts_mono (subset_insert v ({s,t} : Finset (E 4)))
      omega
    have hL : L = insert z {v,s,t} := by rw [hfull,union_comm,singleton_union]
    have h0 : noncontacts L ≤ 3 := R.link_cost H hx
    rw [hL,noncontacts_insert (by simp [hzv,hzs,hzt]),hmiss] at h0
    omega
  rcases hside with h|h
  · have htv : dist t v = 1 := by rwa [dist_comm]
    refine ⟨t,v,s,z,?_,htv,h₁,h,H.three_step hx htl hv hsl hzL (Ne.symm hst)
      (Ne.symm hzv) htv h₁ h⟩
    change L = {t,v,s,z}
    exact hfull.trans (by
      ext y
      simp only [mem_union,mem_insert,mem_singleton]
      tauto)
  · have hsv : dist s v = 1 := by rwa [dist_comm]
    refine ⟨s,v,t,z,?_,hsv,h₂,h,H.three_step hx hsl hv htl hzL hst
      (Ne.symm hzv) hsv h₂ h⟩
    change L = {s,v,t,z}
    rw [hfull]
    ext y
    simp only [mem_union,mem_insert,mem_singleton]
    tauto

#print axioms RegularEight.path
end ContactProofs.PaperA
