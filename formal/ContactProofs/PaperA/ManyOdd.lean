/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.ManySigns
import ContactProofs.PaperA.AddClique
import ContactProofs.PaperA.CapBounds

/-! # The integral-threshold construction in arbitrary offset -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d j : ℕ}

/-- Touching caps can also be required to agree on a final coordinate,
as needed by the equality example of Corollary `cor:j`. -/
theorem many_caps (hsign : ManySigns) (hj : 1 ≤ j) (hd : 900*(j+2)^2 ≤ d)
    (ho : Values.OddSquare d) (e : Fin d) :
    ∃ s : Fin (j+1) → Finset (Fin d), (∀ i, e ∉ s i) ∧
      ∀ i l, i ≠ l → dist (cap (s i)) (cap (s l)) = 1 := by
  obtain ⟨k,hk⟩ := even_threshold ho
  obtain ⟨hl,hu⟩ := sign_range hj hd (k := k) (by linarith) hk.ge
  obtain ⟨s,hsub,he⟩ := hsign j k hl d (univ.erase e) (by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega)
  refine ⟨s,fun i hi => notMem_erase e univ (hsub i hi),fun i l hil => ?_⟩
  rw [cap_contact_iff (show 1 ≤ d by omega),he i l hil,hk]
  push_cast <;> rfl

theorem many_lower_odd (hsign : ManySigns) (hj : 1 ≤ j) (hd : 900*(j+2)^2 ≤ d)
    (ho : Values.OddSquare d) : manyValue d j ∈ contactCounts d (2*d+j) := by
  have hd1 : 1 ≤ d := by nlinarith
  obtain ⟨s,_,hs⟩ := many_caps hsign hj hd ho ⟨0,hd1⟩
  refine clique_lower (a := 0) hd1 (fun i : Fin j => cap (s i.castSucc))
    (fun i => cap_separated hd1 _) ?_ (fun i => by rw [cap_degree hd1,add_zero]) ?_
  · intro i l h
    exact hs _ _ (fun he => h (Fin.ext (congrArg (fun a : Fin (j+1) => a.val) he)))
  · simp [manyLoss,ho]

#print axioms many_caps
#print axioms many_lower_odd

end ContactProofs.PaperA
