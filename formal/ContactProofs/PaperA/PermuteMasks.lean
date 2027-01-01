/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Statements

/-! # Moving sign masks and a distinguished coordinate -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {s t : Finset (Fin d)}

/-- A permutation taking one prescribed mask to another of equal size. -/
theorem permute_masks (hc : s.card = t.card) :
    ∃ p : Equiv.Perm (Fin d), ∀ i, p i ∈ t ↔ i ∈ s := by
  let P := fun i : Fin d => i ∈ s
  let Q := fun i : Fin d => i ∈ t
  have he : Fintype.card {i // P i} = Fintype.card {i // Q i} := by
    change Fintype.card ↥s = Fintype.card ↥t
    simpa only [Fintype.card_coe] using hc
  have he' : Fintype.card {i // ¬ P i} = Fintype.card {i // ¬ Q i} := by
    rw [Fintype.card_subtype_compl P,Fintype.card_subtype_compl Q,he]
  let a := Fintype.equivOfCardEq he
  let b := Fintype.equivOfCardEq he'
  let e := Equiv.sumCompl P
  let f := Equiv.sumCompl Q
  let p := e.symm.trans ((Equiv.sumCongr a b).trans f)
  refine ⟨p,fun i => ?_⟩
  obtain ⟨z,rfl⟩ := e.surjective i
  change f (Equiv.sumCongr a b (e.symm (e z))) ∈ t ↔ e z ∈ s
  rw [e.symm_apply_apply]
  cases z with
  | inl u => exact iff_of_true (a u).property u.property
  | inr v => exact iff_of_false (b v).property v.property

theorem permute_marked {e f : Fin d} (hs : e ∉ s) (ht : f ∉ t) (hc : s.card = t.card) :
    ∃ p : Equiv.Perm (Fin d), p e = f ∧ ∀ i, p i ∈ t ↔ i ∈ s := by
  obtain ⟨p,hp⟩ := permute_masks hc
  have hn : p e ∉ t := fun h => hs ((hp e).mp h)
  refine ⟨p.trans (Equiv.swap (p e) f),Equiv.swap_apply_left _ _,fun i => ?_⟩
  change Equiv.swap (p e) f (p i) ∈ t ↔ i ∈ s
  rw [← hp i]
  by_cases ha : p i = p e
  · rw [ha,Equiv.swap_apply_left]
    exact iff_of_false ht hn
  by_cases hb : p i = f
  · rw [hb,Equiv.swap_apply_right]
    exact iff_of_false hn ht
  rw [Equiv.swap_apply_of_ne_of_ne ha hb]

#print axioms permute_masks
#print axioms permute_marked

end ContactProofs.PaperA
