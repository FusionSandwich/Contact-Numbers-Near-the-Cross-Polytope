/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.CompletionFrame
import ContactProofs.PaperA.HybridNormal

/-! # Classification of maximizing completions of a cross-polytope -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {X : Finset (E d)} {x y : E d}

theorem type_of_hybrid (hd : 5 ≤ d) (h : TwoExterior x y)
    (hx : ∃ s, x = cap s) (hc : degree (cross d) y = d-1) (ht : dist x y = 1)
    (g : Congruent (completion x y) X) : HasType 0 X := by
  obtain ⟨s,rfl⟩ := hx
  obtain ⟨ho,e,t,he,hk,hn⟩ := hybrid_normal hd s y h.right hc (by rwa [dist_comm])
  exact Or.inl ⟨cap t,hybrid e t.card,Or.inr ⟨rfl,ho,e,t,he,hk,rfl,rfl⟩,hn.trans g⟩

theorem type_of_caps (hd : 5 ≤ d) (s t : Finset (Fin d))
    (hs : 1 ≤ dist (cap s) (cap t))
    (ht : Values.OddSquare d → dist (cap s) (cap t) = 1)
    (g : Congruent (completion (cap s) (cap t)) X) : HasType (hamming s t) X := by
  have hd1 : 1 ≤ d := by omega
  have hle : hamming s t ≤ d := by
    unfold hamming
    simpa using card_le_univ ((s \ t) ∪ (t \ s))
  have hk : CapIndex d (hamming s t) :=
    ⟨hle,(cap_sep_iff hd1 s t).mp hs,fun h => (cap_contact_iff hd1 s t).mp (ht h)⟩
  exact Or.inl ⟨cap s,cap t,Or.inl ⟨hk,s,t,rfl,rfl,rfl⟩,g⟩

/-- Necessity of the two core models of Theorem `th:list`, independent of
the global containment step. -/
theorem core_classification (hd : 5 ≤ d) (h : AtValue X) (hc : ContainsCross X) :
    ∃ k, HasType k X := by
  obtain ⟨x,y,hxy,g⟩ := completion_frame h.1 h.2.1 hc
  have hg := g.contacts_eq.symm.trans h.2.2
  rcases completion_cases (by omega) hxy hg with
    ⟨s,t,rfl,rfl,ht⟩ | ⟨s,hx,hy,ht⟩ | ⟨t,hy,hx,ht⟩
  · exact ⟨_,type_of_caps hd s t hxy.apart ht g⟩
  · exact ⟨_,type_of_hybrid hd hxy ⟨s,hx⟩ hy ht g⟩
  · rw [completion_swap] at g
    exact ⟨_,type_of_hybrid hd hxy.rev ⟨t,hy⟩ hx ht g⟩

#print axioms core_classification

end ContactProofs.PaperA
