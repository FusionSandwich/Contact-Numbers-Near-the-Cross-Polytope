/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.CoreRecognition
import ContactProofs.PaperA.ListModels

/-! # The deficit equation for a maximizing completion -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {X : Finset (E d)} {x y : E d}

/-- Put the core into standard position, retaining both exterior vertices. -/
theorem completion_frame (hn : X.card = 2*d+2) (hs : Separated X) (hc : ContainsCross X) :
    ∃ x y : E d, TwoExterior x y ∧ Congruent (completion x y) X := by
  obtain ⟨f,hf⟩ := hc
  let S := (cross d).image f
  have hk : S.card = 2*d := (card_image_of_injective _ f.injective).trans (cross_card d)
  have hsub : S ⊆ X := hf
  have he : (X \ S).card = 2 := by rw [card_sdiff_of_subset hsub,hn,hk]; omega
  obtain ⟨u,v,huv,hp⟩ := card_eq_two.mp he
  have hu : u ∈ X \ S := by rw [hp]; simp
  have hv : v ∈ X \ S := by rw [hp]; simp
  have sep (a : E d) (ha : a ∈ X \ S) (b : E d) (hb : b ∈ cross d) :
      1 ≤ dist (f.symm a) b := by
    have hfb : f b ∈ S := mem_image_of_mem f hb
    rw [← f.isometry.dist_eq,f.apply_symm_apply]
    exact hs (mem_sdiff.mp ha).1 (hsub hfb) (fun h => (mem_sdiff.mp ha).2 (h ▸ hfb))
  refine ⟨f.symm u,f.symm v,⟨sep u hu,sep v hv,?_⟩,f,?_⟩
  · rw [f.symm.isometry.dist_eq]
    exact hs (mem_sdiff.mp hu).1 (mem_sdiff.mp hv).1 huv
  · rw [completion,image_insert,image_insert,f.apply_symm_apply,f.apply_symm_apply]
    have heq := union_sdiff_of_subset hsub
    rw [hp] at heq
    change insert v (insert u S) = X
    refine Eq.trans ?_ heq
    ext z
    simp only [mem_insert,mem_union,mem_singleton]
    tauto

theorem TwoExterior.gain (h : TwoExterior x y) (hd : 1 ≤ d)
    (hc : contacts (completion x y) = twoMoreValue d) :
    degree (cross d) x + degree (cross d) y + (if dist x y = 1 then 1 else 0) =
      2*d + (if Values.OddSquare d then 1 else 0) := by
  have hg := (pair_spec (cross_separated d) h.left h.right h.apart).2.2
  rw [cross_contacts] at hg
  unfold completion twoMoreValue at hc
  have hh := core_plus_two hd
  omega

/-- The two ways to spend at most one lost contact in the completion equation. -/
theorem deficit_cases {a b : ℕ} (ha : a ≤ d) (hb : b ≤ d) (p q : Prop) [Decidable p]
    [Decidable q] (h : a + b + (if p then 1 else 0) = 2*d + (if q then 1 else 0)) :
    (a = d ∧ b = d ∧ (q → p)) ∨
    (a = d ∧ b = d-1 ∧ p) ∨ (b = d ∧ a = d-1 ∧ p) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp,hq] at h ⊢ <;> omega

theorem completion_cases (hd : 1 ≤ d) (h : TwoExterior x y)
    (hc : contacts (completion x y) = twoMoreValue d) :
    (∃ s t : Finset (Fin d), x = cap s ∧ y = cap t ∧ (Values.OddSquare d → dist x y = 1)) ∨
    (∃ s : Finset (Fin d), x = cap s ∧ degree (cross d) y = d-1 ∧ dist x y = 1) ∨
    (∃ s : Finset (Fin d), y = cap s ∧ degree (cross d) x = d-1 ∧ dist y x = 1) := by
  obtain ⟨hx,hx'⟩ := cross_bound hd h.left
  obtain ⟨hy,hy'⟩ := cross_bound hd h.right
  rcases deficit_cases hx hy (dist x y = 1) (Values.OddSquare d) (h.gain hd hc) with
    ⟨a,b,hp⟩ | ⟨a,b,hp⟩ | ⟨b,a,hp⟩
  · obtain ⟨s,hs⟩ := hx'.mp a
    obtain ⟨t,ht⟩ := hy'.mp b
    exact Or.inl ⟨s,t,hs,ht,hp⟩
  · obtain ⟨s,hs⟩ := hx'.mp a
    exact Or.inr (Or.inl ⟨s,hs,b,hp⟩)
  · obtain ⟨s,hs⟩ := hy'.mp b
    exact Or.inr (Or.inr ⟨s,hs,a,by rwa [dist_comm]⟩)

#print axioms completion_frame
#print axioms completion_cases

end ContactProofs.PaperA
