/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Next.Budget
import ContactProofs.Next.Prereq.Robust

/-! # Eleven §§3–4, the nine-point bound and persistence after one deletion -/

open Classical Finset
noncomputable section
namespace ContactProofs.Next
open PaperA

variable {X S : Points}

/-- The nine-point conclusion of Eleven §3, local to a counterexample.
It is proved by `Bad.nine` and used in the two deletion arguments of §4. -/
def NineBound (X : Points) : Prop :=
  ∀ S ⊆ X, S.card = 9 → 10 ≤ noncontacts S

theorem Bad.heavy (b : Bad X) (h : S ⊆ X) (hn : 8 ≤ S.card) : ∃ U, HeavyPart S U := by
  by_contra hx
  have hh : ∀ C ∈ components (N S), ¬ Supercritical (N S) C :=
    fun C hC hs => hx ⟨_,C,hC,hs,rfl⟩
  obtain ⟨c,hc⟩ := extract_center b.sep h (by omega) hh
  exact (b.no_eight c).not_ge (hn.trans (card_le_card hc))

theorem Bad.robust (b : Bad X) (h : S ⊆ X) (hn : 9 ≤ S.card) : Robust S := by
  refine ⟨b.heavy h (by omega), fun a ha => b.heavy ((erase_subset a S).trans h) ?_⟩
  rw [card_erase_of_mem ha]
  omega

#print axioms Bad.robust
end ContactProofs.Next
