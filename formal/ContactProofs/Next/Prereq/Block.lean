/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Next.Prereq.BlockKernel

/-! # Paper A, Lemma `lem:block` -/

open Classical Matrix Finset
noncomputable section
namespace ContactProofs.Next
open ContactProofs.PaperA

/-- The whole block lemma, for any choice of surviving components.
The maximum-degree implication includes cycles and is also the form
needed in the deletion argument. -/
def BlockLemma : Prop :=
  ∀ d : ℕ, ∀ S U : Finset (E d), ∀ D : E d → Finset (E d), Deletions S U D →
    let B := central S D
    B ⊆ U ∧ 2 ≤ B.card ∧ Linked B ∧ (∀ v ∈ B, Linked (B.erase v)) ∧
    (∀ T V : Finset (E d), ∀ D' : E d → Finset (E d), Deletions T V D' →
      T ⊆ S → central T D' ⊆ B) ∧
    (B.card = 2 → Module.finrank ℝ (1 - N S).mulVecLin.ker ≤ 1) ∧
    ((∀ x ∈ B, (neighbors B x).card ≤ 2) → Module.finrank ℝ (1 - N S).mulVecLin.ker ≤ 2)

/-- Lemma `lem:block`. The data in the statement exist for every robust
separated set by `Robust.data`. -/
theorem block : BlockLemma := by
  intro d S U D h
  exact ⟨h.family.subset, h.family.two_le, h.family.central_linked,
    fun _ hv => h.family.erase_linked hv, fun _ _ _ h' => h.nesting h',
    h.nullity_one, h.nullity_two⟩

/-- The block admits a deletion of degree at least three while the nullity
lower bound is at least three. -/
theorem high_block_degree {d : ℕ} {S U : Finset (E d)} {D : E d → Finset (E d)}
    (h : Deletions S U D) (hn : d + 5 ≤ S.card) :
    ∃ x ∈ central S D, 3 ≤ (neighbors (central S D) x).card := by
  by_contra! hlow
  have hi := h.nullity_two (fun x hx => Nat.le_of_lt_succ (hlow x hx))
  have hbound := nullity S
  omega

#print axioms block
#print axioms high_block_degree
end ContactProofs.Next
