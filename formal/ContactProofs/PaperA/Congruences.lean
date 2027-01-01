/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.CoreUpper

/-! # Congruence and changes of coordinates for Theorem `th:list` -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {X Y Z : Finset (E d)}

theorem Congruent.refl (X : Finset (E d)) : Congruent X X := by
  refine ⟨IsometryEquiv.refl _,?_⟩
  change X.image id = X
  exact image_id

theorem Congruent.symm (h : Congruent X Y) : Congruent Y X := by
  obtain ⟨f,rfl⟩ := h
  refine ⟨f.symm,?_⟩
  rw [image_image, show (⇑f.symm ∘ ⇑f) = id from funext f.symm_apply_apply, image_id]

theorem Congruent.trans (h : Congruent X Y) (g : Congruent Y Z) : Congruent X Z := by
  obtain ⟨f,rfl⟩ := h
  obtain ⟨k,rfl⟩ := g
  refine ⟨f.trans k,?_⟩
  rw [image_image]
  rfl

theorem Congruent.card_eq (h : Congruent X Y) : Y.card = X.card := by
  obtain ⟨f,rfl⟩ := h
  exact card_image_of_injective _ f.injective

theorem Congruent.separated (h : Congruent X Y) (hs : Separated X) : Separated Y := by
  obtain ⟨f,rfl⟩ := h
  intro x hx y hy hn
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  rw [f.isometry.dist_eq]
  exact hs hu hv (fun he => hn (congrArg f he))

theorem Congruent.core (h : Congruent X Y) (hc : ContainsCross X) : ContainsCross Y := by
  obtain ⟨S,hS,he⟩ := (containsCross_iff X).mp hc
  obtain ⟨f,rfl⟩ := h
  exact (containsCross_iff _).mpr ⟨_,image_mono (f := f) hS,he.trans ⟨f,rfl⟩⟩

/-- The two exterior points in a specified order. -/
def completion (x y : E d) : Finset (E d) := insert y (insert x (cross d))

theorem completion_core (x y : E d) : ContainsCross (completion x y) :=
  (containsCross_iff _).mpr ⟨_,(subset_insert x _).trans (subset_insert y _),Congruent.refl _⟩

theorem completion_swap (x y : E d) : completion x y = completion y x := by
  unfold completion
  exact insert_comm _ _ _

theorem completion_map (f : E d ≃ᵢ E d) (hf : (cross d).image f = cross d) (x y : E d) :
    Congruent (completion x y) (completion (f x) (f y)) := by
  refine ⟨f,?_⟩
  rw [completion,completion,image_insert,image_insert,hf]

#print axioms Congruent.separated
#print axioms Congruent.core
#print axioms completion_map

end ContactProofs.PaperA
