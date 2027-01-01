/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Propagation
import ContactProofs.Values.Basics
import ContactProofs.Next.NineLower

/-! # Eleven §1, ten-point input and the lower certificate -/

open Classical Finset Matrix
noncomputable section
namespace ContactProofs.Next
open PaperA

abbrev Points := Finset (E 4)

/-- The ten-point upper bound from Endpoints §4. -/
def TenUpper : Prop := ∀ e ∈ contactCounts 4 10, e ≤ 32

/-- A putative counterexample to Eleven. -/
structure Bad (X : Points) : Prop where
  sep : Separated X
  size : X.card = 11
  range : noncontacts X = 16 ∨ noncontacts X = 17
  ten : ∀ S ⊆ X, S.card = 10 → 13 ≤ noncontacts S

variable {X : Points}

theorem Bad.edges (b : Bad X) : noncontacts X ≤ 17 := by
  rcases b.range with h | h <;> omega

theorem lower_eleven : 37 ∈ contactCounts 4 11 := lower4_11

theorem bad_of_large (ht : TenUpper) (hs : Separated X) (hn : X.card = 11)
    (he : 37 < contacts X) : Bad X := by
  refine ⟨hs, hn, ?_, ?_⟩
  · have h := Values.deletion_proof 4 11 32 (by decide) ht (contacts X) ⟨X,hn,hs,rfl⟩
    change contacts X ≤ 39 at h
    rw [noncontacts, hn, show Nat.choose 11 2 = 55 by decide]
    omega
  · intro S hS hn'
    have h := ht (contacts S) ⟨S,hn',Values.sep_sub hs hS,rfl⟩
    rw [noncontacts,hn',show Nat.choose 10 2 = 45 by decide]
    omega

def Mark (X : Points) (x : E 4) : Prop := (neighbors X x).card = 4

#print axioms lower_eleven
#print axioms bad_of_large

end ContactProofs.Next
