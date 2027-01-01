/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FreeCoordinate

/-! # The forbidden triangle in the quadratic range -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ}

/-- A one-axis miss as defined by the contact count. -/
def OneMiss (x : E d) : Prop :=
  (∀ z ∈ cross d, 1 ≤ dist x z) ∧ degree (cross d) x = d-1

/-- Local estimate, in every dimension from eight on.
The arithmetic hypothesis expresses the nonzero fractional part of M. -/
def ManyTriangle : Prop :=
  ∀ d : ℕ, 8 ≤ d → ¬ Values.OddSquare d → ∀ s : Finset (Fin d),
    ∀ x y : E d, OneMiss x → OneMiss y → dist x (cap s) = 1 → dist y (cap s) = 1 →
      dist x y ≠ 1

/-- The contact count singles out exactly one free coordinate. -/
theorem OneMiss.coords {x : E d} (h : OneMiss x) (hd : 1 ≤ d) :
    ∃ (v : Fin d → ℝ) (e : Fin d), x = site v ∧ 0 < height v ∧
      |v e| < height v ∧ ∀ i, i ≠ e → |v i| = height v := by
  obtain ⟨v,rfl⟩ := site_surjective x
  have hv := (site_separated_iff v).mp h.1
  obtain ⟨e,hl,he⟩ := free_coordinate hd hv h.2
  exact ⟨v,e,rfl,height_pos hd hv,hl,he⟩

#print axioms OneMiss.coords

end ContactProofs.PaperA
