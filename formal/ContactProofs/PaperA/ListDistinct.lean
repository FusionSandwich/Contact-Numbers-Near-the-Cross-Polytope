/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.TypeDistance
import ContactProofs.PaperA.CapOrbits

/-! # Uniqueness of each type and separation of the types -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d k l : ℕ} {x y u v : E d} {X Y : Finset (E d)}

/-- Equal indices give congruent models. -/
theorem model_congruent (hd : 5 ≤ d) (h : PairModel k x y) (g : PairModel k u v) :
    Congruent (completion x y) (completion u v) := by
  have hd1 : 1 ≤ d := by omega
  rcases h with ⟨ha,s,t,hst,rfl,rfl⟩ | ⟨hz,_,e,s,he,hs,rfl,rfl⟩
  · rcases g with ⟨_,s',t',h',rfl,rfl⟩ | ⟨hz,_⟩
    · exact cap_pair_congruent (hst.trans h'.symm)
    · exact ((ha.pos hd1).ne' hz).elim
  · rcases g with ⟨hb,_⟩ | ⟨_,_,f,t,hf,ht,rfl,rfl⟩
    · exact ((hb.pos hd1).ne' hz).elim
    · exact hybrid_congruent he hf (hs.trans ht.symm)

theorem ExceptionalCopy.no_core (he : ExceptionalCopy X) : ¬ ContainsCross X := by
  obtain ⟨h5,h⟩ := he
  subst d
  change Congruent exceptional X at h
  exact fun hc => exceptional_no_cross (h.symm.core hc)

theorem ExceptionalCopy.congruent (he : ExceptionalCopy X) (he' : ExceptionalCopy Y) :
    Congruent X Y := by
  obtain ⟨h5,h⟩ := he
  subst d
  obtain ⟨_,h'⟩ := he'
  change Congruent exceptional X at h
  change Congruent exceptional Y at h'
  exact h.symm.trans h'

theorem PairModel.le (h : PairModel k x y) : k ≤ d := by
  rcases h with ⟨ha,_⟩ | ⟨hz,_⟩
  · exact ha.1
  · omega

/-- Forgetting the displayed core does not identify any distinct entries
in the list, including in dimension five. -/
theorem type_congruent (hd : 5 ≤ d) (h : HasType k X) (g : HasType l Y) :
    Congruent X Y ↔ k = l := by
  rcases h with ⟨x,y,hp,hx⟩ | ⟨hk,he⟩ <;> rcases g with ⟨u,v,hq,hy⟩ | ⟨hl,hf⟩
  · constructor
    · intro hh
      exact index_of_congruent hd hp hq (hx.trans (hh.trans hy.symm))
    · intro hh
      subst l
      exact hx.symm.trans ((model_congruent hd hp hq).trans hy)
  · exact iff_of_false (fun hxy => hf.no_core ((hx.trans hxy).core (completion_core x y)))
      (by have := hp.le; omega)
  · exact iff_of_false (fun hxy => he.no_core ((hy.trans hxy.symm).core (completion_core u v)))
      (by have := hq.le; omega)
  · exact iff_of_true (he.congruent hf) (hk.trans hl.symm)

#print axioms model_congruent
#print axioms type_congruent

end ContactProofs.PaperA
