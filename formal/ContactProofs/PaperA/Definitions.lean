/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Statements

/-! # The cross-polytope and copies under ambient isometries -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ}

/-- The positive vertex on a coordinate axis. -/
def axis (i : Fin d) : E d := EuclideanSpace.single i (1 / Real.sqrt 2)

/-- Both endpoints of an antipodal pair, with `true` denoting the positive one. -/
def vertex (a : Fin d × Bool) : E d := if a.2 then axis a.1 else -axis a.1

/-- The set `V_d` in the introduction. -/
def cross (d : ℕ) : Finset (E d) := univ.image (vertex (d := d))

@[simp] theorem mem_cross {x : E d} :
    x ∈ cross d ↔ ∃ i : Fin d, x = axis i ∨ x = -axis i := by
  constructor
  · intro hx
    obtain ⟨⟨i, b⟩, _, rfl⟩ := mem_image.mp hx
    refine ⟨i, ?_⟩
    cases b <;> simp [vertex]
  · rintro ⟨i, rfl | rfl⟩
    · exact mem_image.mpr ⟨(i, true), mem_univ _, rfl⟩
    · exact mem_image.mpr ⟨(i, false), mem_univ _, rfl⟩

/-- Congruence of two finite configurations in the ambient Euclidean space. -/
def Congruent (X Y : Finset (E d)) : Prop :=
  ∃ f : E d ≃ᵢ E d, X.image f = Y

/-- Containment of a congruent copy of the regular cross-polytope. -/
def ContainsCross (X : Finset (E d)) : Prop :=
  ∃ f : E d ≃ᵢ E d, (cross d).image f ⊆ X

theorem containsCross_iff (X : Finset (E d)) :
    ContainsCross X ↔ ∃ Y ⊆ X, Congruent (cross d) Y := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨_, hf, f, rfl⟩
  · rintro ⟨Y, hY, f, rfl⟩
    exact ⟨f, hY⟩

end ContactProofs.PaperA
