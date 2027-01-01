/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Next.Inputs

/-! # Geometric meaning of a residue in its displayed labelling -/

namespace ContactProofs.Next

structure Realisation {n d : ℕ} (r : Residue n) (p : Fin n → E d) : Prop where
  sep : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j)
  adj : ∀ i j : Fin n, (r.row i).testBit j.val = true ↔ 1 < dist (p i) (p j)
  unit : ∀ i j : Fin n, 2^i.val + 2^j.val ∈ r.units → i ≠ j → dist (p i) (p j) ^ 2 = 2

def Excludes (d : ℕ) {n : ℕ} (L : List (Residue n)) : Prop :=
  ∀ r ∈ L, ∀ p : Fin n → E d, Realisation r p → False

variable {n d : ℕ} {r : Residue n} {p : Fin n → E d}

theorem Realisation.contact (h : Realisation r p) (i j : Fin n)
    (he : i ≠ j ∧ (r.row i).testBit j.val = false) : dist (p i) (p j) = 1 := by
  refine le_antisymm (le_of_not_gt ?_) (h.sep _ _ he.1)
  intro hlt
  have h' := (h.adj i j).mpr hlt
  simp [he.2] at h'

end ContactProofs.Next
