/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Statements

/-! Handshake identity for the contact graph. -/

open Classical Finset

namespace ContactProofs
namespace Incidence

variable {d : ℕ}

private noncomputable def adj (x y : E d) : ℕ := if dist x y = 1 then 1 else 0

private theorem double_sum_even (S : Finset (E d)) :
    Even (∑ x ∈ S, ∑ y ∈ S, adj x y) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨m + ∑ x ∈ S, adj a x, ?_⟩
    have hs : ∀ x, adj x a = adj a x := fun x => by unfold adj; rw [dist_comm]
    have hz : adj a a = 0 := by simp [adj]
    rw [sum_insert ha]
    simp only [sum_insert ha, sum_add_distrib, hz, hs, hm]
    omega

/-- Handshake identity, including the exact division in the definition of contacts. -/
theorem sum_degree (S : Finset (E d)) :
    ∑ x ∈ S, degree S x = 2 * contacts S := by
  have hdeg (x : E d) : degree S x = ∑ y ∈ S, adj x y := by
    simp [degree, adj]
  have hprod : (S.offDiag.filter fun p => dist p.1 p.2 = 1) =
      ((S ×ˢ S).filter fun p => dist p.1 p.2 = 1) := by
    ext ⟨x,y⟩
    by_cases h : x = y
    · simp [h]
    · simp [h, and_assoc]
  have hc : ((S ×ˢ S).filter fun p => dist p.1 p.2 = 1).card =
      ∑ x ∈ S, ∑ y ∈ S, adj x y := by
    rw [← sum_product' S S adj]
    simp [adj]
  simp only [hdeg, contacts, hprod, hc]
  obtain ⟨m, hm⟩ := double_sum_even S
  omega

end Incidence
end ContactProofs
