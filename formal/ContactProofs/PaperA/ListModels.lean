/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.ListCodes
import ContactProofs.PaperA.Congruences
import ContactProofs.PaperA.ExceptionCopy
import ContactProofs.PaperA.Constructions

/-! # Models and all realizations in Theorem `th:list` -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d k : ℕ} {X : Finset (E d)} {x y : E d}

/-- Each model with a core is presented in standard coordinates. -/
def PairModel (k : ℕ) (x y : E d) : Prop :=
  (CapIndex d k ∧ ∃ s t : Finset (Fin d), hamming s t = k ∧ x = cap s ∧ y = cap t) ∨
  (k = 0 ∧ ¬ Values.OddSquare d ∧ ∃ (e : Fin d) (s : Finset (Fin d)),
    e ∉ s ∧ s.card = ⌊threshold d⌋₊ ∧ x = cap s ∧ y = hybrid e s.card)

def HasType (k : ℕ) (X : Finset (E d)) : Prop :=
  (∃ x y : E d, PairModel k x y ∧ Congruent (completion x y) X) ∨
    (k = d+1 ∧ ExceptionalCopy X)

/-- The size, separation, and target count of a maximizing configuration. -/
def AtValue (X : Finset (E d)) : Prop :=
  X.card = 2*d+2 ∧ Separated X ∧ contacts X = twoMoreValue d

theorem AtValue.transport {Y : Finset (E d)} (h : AtValue X) (g : Congruent X Y) :
    AtValue Y :=
  ⟨g.card_eq.trans h.1,g.separated h.2.1,g.contacts_eq.trans h.2.2⟩

theorem PairModel.index (h : PairModel k x y) (hd : 5 ≤ d) : k ∈ coreIndices d := by
  rw [mem_coreIndices hd]
  rcases h with ⟨hc,_⟩ | ⟨hz,ho,_⟩
  · exact Or.inl hc
  · exact Or.inr ⟨hz,ho⟩

theorem PairModel.atValue (h : PairModel k x y) (hd : 5 ≤ d) :
    AtValue (completion x y) := by
  have hd1 : 1 ≤ d := by omega
  rcases h with ⟨hc,s,t,hk,rfl,rfl⟩ | ⟨_,ho,e,s,he,hk,rfl,rfl⟩
  · have hst : threshold d ≤ hamming s t := by rw [hk]; exact hc.2.1
    obtain ⟨hn,hs,ht⟩ := two_cap_spec hd1 s t hst
    refine ⟨hn,hs,?_⟩
    unfold completion
    rw [ht,hk,twoMoreValue]
    by_cases ho : Values.OddSquare d
    · rw [if_pos (hc.2.2 ho),if_pos ho]
    · rw [if_neg (hc.strict hd1 ho).ne,if_neg ho]
  · have hwin : threshold d - 1 < s.card ∧ (s.card : ℝ) < threshold d := by
      rw [hk]
      exact (threshold_floor hd ho).2.2
    unfold AtValue
    rw [twoMoreValue,if_neg ho,add_zero]
    exact hybrid_spec (by omega) e s he hwin

theorem HasType.index (h : HasType k X) (hd : 5 ≤ d) : k ∈ typeIndices d := by
  rw [mem_typeIndices hd]
  rcases h with ⟨x,y,hp,_⟩ | ⟨hk,he,_⟩
  · exact Or.inl ((mem_coreIndices hd).mp (hp.index hd))
  · exact Or.inr ⟨hk,he⟩

theorem HasType.atValue (h : HasType k X) (hd : 5 ≤ d) : AtValue X := by
  rcases h with ⟨x,y,hp,hc⟩ | ⟨_,h5,he⟩
  · exact (hp.atValue hd).transport hc
  · subst d
    have hval : AtValue exceptional := by
      unfold AtValue
      rw [twoMoreValue,if_neg five_nonintegral]
      exact exceptional_spec
    exact hval.transport he

/-- Every index in the list has a concrete realizing set. -/
theorem realize_type (hd : 5 ≤ d) (hk : k ∈ typeIndices d) :
    ∃ X : Finset (E d), HasType k X := by
  rcases (mem_typeIndices hd).mp hk with (hc | ⟨rfl,ho⟩) | ⟨rfl,h5⟩
  · obtain ⟨s,t,he,_⟩ := cap_pair_at (by omega) hc.1 hc.2.1
    exact ⟨_,Or.inl ⟨cap s,cap t,Or.inl ⟨hc,s,t,he,rfl,rfl⟩,Congruent.refl _⟩⟩
  · obtain ⟨e,s,he,hs,_⟩ := exists_hybrid hd ho
    exact ⟨_,Or.inl ⟨cap s,hybrid e s.card,Or.inr ⟨rfl,ho,e,s,he,hs,rfl,rfl⟩,
      Congruent.refl _⟩⟩
  · subst d
    exact ⟨exceptional,Or.inr ⟨rfl,rfl,Congruent.refl _⟩⟩

#print axioms HasType.atValue
#print axioms realize_type

end ContactProofs.PaperA
