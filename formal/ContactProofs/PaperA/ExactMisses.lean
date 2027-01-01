/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.SphereMisses
import ContactProofs.PaperA.Connected

/-! # Equality in the exterior term of equation `eq:budget` -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {Z : Finset (E d)} {c x : E d}

/-- When the bound on misses is attained, the map taking a missed
vertex to its critical component is one-to-one and onto. -/
theorem OnSphere.exact_misses (hc : OnSphere Z c) (hZ : Separated Z)
    (hx : dist x c ^ 2 ≠ 1/2) (hm : misses Z x = (criticalParts (N Z)).card) :
    (∀ i : Z, dist x i.val ≠ 1 → piece (N Z) i ∈ criticalParts (N Z)) ∧
    (∀ C ∈ criticalParts (N Z), ∃! i : Z, i ∈ C ∧ dist x i.val ≠ 1) := by
  let A := criticalParts (N Z)
  have hex (C : A) : ∃ i ∈ C.val, dist x i.val ≠ 1 := hc.misses_critical hZ hx C.property
  choose f hf using hex
  let g := fun C : A => (f C).val
  have hpiece (C : A) : piece (N Z) (f C) = C.val :=
    piece_eq (mem_filter.mp C.property).1 (hf C).1
  have hinj : Function.Injective g := by
    intro C D he
    have h : f C = f D := Subtype.val_injective he
    apply Subtype.ext
    rw [← hpiece C, ← hpiece D, h]
  have him : univ.image g = Z.filter (fun y => dist x y ≠ 1) := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨C,_,rfl⟩ := mem_image.mp hy
      exact mem_filter.mpr ⟨(f C).property,(hf C).2⟩
    · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_coe]
      exact hm.le
  have hit (i : Z) (hi : dist x i.val ≠ 1) : ∃ C : A, f C = i := by
    have h : i.val ∈ univ.image g := by rw [him]; exact mem_filter.mpr ⟨i.property,hi⟩
    obtain ⟨C,_,he⟩ := mem_image.mp h
    exact ⟨C,Subtype.val_injective he⟩
  constructor
  · intro i hi
    obtain ⟨C,rfl⟩ := hit i hi
    rw [hpiece]
    exact C.property
  · intro C hC
    let B : A := ⟨C,hC⟩
    refine ⟨f B,hf B,?_⟩
    rintro j ⟨hj,hne⟩
    obtain ⟨D,hd⟩ := hit j hne
    have he : D = B := by
      apply Subtype.ext
      exact (hpiece D).symm.trans (by rw [hd]; exact piece_eq (mem_filter.mp hC).1 hj)
    exact hd.symm.trans (congrArg f he)

/-- Every vertex in a subcritical component is touched. -/
theorem OnSphere.touches_rest (hc : OnSphere Z c) (hZ : Separated Z)
    (hx : dist x c ^ 2 ≠ 1/2) (hm : misses Z x = (criticalParts (N Z)).card)
    (i : Z) (hi : piece (N Z) i ∉ criticalParts (N Z)) : dist x i.val = 1 :=
  Classical.byContradiction fun h => hi ((hc.exact_misses hZ hx hm).1 i h)

#print axioms OnSphere.exact_misses
#print axioms OnSphere.touches_rest
end ContactProofs.PaperA
