/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Congruences
import ContactProofs.PaperA.Signed
import ContactProofs.PaperA.PermuteMasks
import ContactProofs.PaperA.Hybrid

/-! # Congruences in the list of completions -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {s t : Finset (Fin d)}

theorem flip_cap (s t : Finset (Fin d)) :
    signed (Equiv.refl _) s (cap t) = cap ((s \ t) ∪ (t \ s)) := by
  rw [cap,cap,signed_site]
  apply congrArg site
  funext i
  by_cases h : i ∈ s <;> by_cases k : i ∈ t <;> simp [capVector,h,k]

theorem permute_cap (p : Equiv.Perm (Fin d)) (hp : ∀ i, p i ∈ s ↔ i ∈ t) :
    signed p ∅ (cap s) = cap t := by
  rw [cap,cap,signed_site]
  apply congrArg site
  funext i
  simp [capVector,hp i]

/-- Move any first cap to the all-positive cap. -/
theorem cap_to_positive (s : Finset (Fin d)) :
    signed (Equiv.refl _) s (cap s) = cap ∅ := by simp [flip_cap]

theorem one_cap_congruent (s t : Finset (Fin d)) :
    Congruent (insert (cap s) (cross d)) (insert (cap t) (cross d)) := by
  have h (u : Finset (Fin d)) :
      Congruent (insert (cap u) (cross d)) (insert (cap ∅) (cross d)) := by
    refine ⟨signed (Equiv.refl _) u,?_⟩
    rw [image_insert,signed_cross,cap_to_positive]
  exact (h s).trans (h t).symm

theorem cap_normal (s t : Finset (Fin d)) :
    Congruent (completion (cap s) (cap t)) (completion (cap ∅) (cap ((s \ t) ∪ (t \ s)))) := by
  have h := completion_map _ (signed_cross (Equiv.refl _) s) (cap s) (cap t)
  rw [cap_to_positive,flip_cap] at h
  exact h

/-- Theorem `th:list`. All pairs at one Hamming distance have the same type. -/
theorem cap_pair_congruent {u v : Finset (Fin d)} (h : hamming s t = hamming u v) :
    Congruent (completion (cap s) (cap t)) (completion (cap u) (cap v)) := by
  refine (cap_normal s t).trans (Congruent.trans ?_ (cap_normal u v).symm)
  unfold hamming at h
  obtain ⟨p,hp⟩ := permute_masks h.symm
  have he := completion_map _ (signed_cross p ∅) (cap ∅) (cap ((s \ t) ∪ (t \ s)))
  rw [permute_cap (s := ∅) (t := ∅) p (by simp),permute_cap p hp] at he
  exact he

theorem permute_hybrid {e f : Fin d} (p : Equiv.Perm (Fin d)) (hp : p f = e) (k : ℕ) :
    signed p ∅ (hybrid e k) = hybrid f k := by
  rw [hybrid,hybrid,signed_site]
  apply congrArg site
  funext i
  simp [hybridVector,← hp]

/-- The exceptional coordinate and the cap sign count determine the hybrid
up to permutations of the axes. -/
theorem hybrid_congruent {e f : Fin d} (he : e ∉ s) (hf : f ∉ t) (hc : s.card = t.card) :
    Congruent (completion (cap s) (hybrid e s.card))
      (completion (cap t) (hybrid f t.card)) := by
  obtain ⟨p,hpf,hp⟩ := permute_marked hf he hc.symm
  have h := completion_map _ (signed_cross p ∅) (cap s) (hybrid e s.card)
  rw [permute_cap p hp,permute_hybrid p hpf] at h
  rwa [hc] at h ⊢

#print axioms one_cap_congruent
#print axioms cap_pair_congruent
#print axioms hybrid_congruent

end ContactProofs.PaperA
