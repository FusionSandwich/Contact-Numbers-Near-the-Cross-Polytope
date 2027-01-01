/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FourEdges
import ContactProofs.PaperA.ExactMisses
import ContactProofs.PaperA.SectionData

/-! # The exterior points in the two four-edge cases of Theorem `th:contain` -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {X : Finset (E d)} {c x y : E d}

/-- The precise incidence and height conclusions used in both cases.
In particular, subcritical vertices are all touched. -/
theorem FourEdges.outside (h : FourEdges X c) (hX : Separated X)
    (hx : x ∈ X \ sphereSlice X c) :
    let Z := sphereSlice X c
    0 < excess c x ∧
    (∀ C ∈ criticalParts (N Z), ∃! i : Z, i ∈ C ∧ dist x i.val ≠ 1) ∧
    (∀ i : Z, piece (N Z) i ∉ criticalParts (N Z) → dist x i.val = 1) ∧
    (∀ z ∈ Z, ⟪ray c x, Real.sqrt 2 • (z - c)⟫ ≤ 1 ∧
      (dist x z = 1 ↔ ⟪ray c x, Real.sqrt 2 • (z - c)⟫ = 1)) := by
  let Z := sphereSlice X c
  have hz : Z ⊆ X := slice_subset X c
  have hc : OnSphere Z c := slice_sphere X c
  have hZ := separated_subset hX hz
  have ha : (criticalParts (N Z)).card = 3 := h.2.2.1
  have hm : misses Z x = (criticalParts (N Z)).card :=
    (h.2.2.2.2.2.2.2 x hx).trans ha.symm
  obtain ⟨hxX,hxZ⟩ := mem_sdiff.mp hx
  have hoff : dist x c ^ 2 ≠ 1/2 := fun he => hxZ (mem_filter.mpr ⟨hxX,he⟩)
  have hs (z : E d) (h : z ∈ Z) : 1 ≤ dist x z :=
    hX hxX (hz h) (fun he => hxZ (he ▸ h))
  have ha' : 0 < (criticalParts (N Z)).card := by omega
  have hp : 0 < excess c x := sub_pos.mpr (hc.radius_gt hZ ha' hoff hs)
  refine ⟨hp,(hc.exact_misses hZ hoff hm).2,hc.touches_rest hZ hoff hm,?_⟩
  intro z h
  have he := ray_contact hp (hc z h)
  exact ⟨he.1.mp (hs z h),he.2⟩

theorem FourEdges.positive_inner (h : FourEdges X c) (hX : Separated X)
    (hx : x ∈ X \ sphereSlice X c) (hy : y ∈ X \ sphereSlice X c) (hne : x ≠ y) :
    0 < ⟪ray c x,ray c y⟫ :=
  ray_positive (h.outside hX hx).1 (h.outside hX hy).1 (h.2.2.2.2.2.2.1 x hx y hy hne)

theorem FourEdges.data (h : FourEdges X c) (hX : Separated X) :
    SectionData (sphereSlice X c) (X \ sphereSlice X c) c where
  dim := h.1
  sphere := slice_sphere X c
  sep := separated_subset hX (slice_subset X c)
  size := h.2.1
  edges := h.2.2.2.1
  count := h.2.2.1
  outside := h.2.2.2.2.2.1
  touch := h.2.2.2.2.2.2.1
  pos _ hx := (h.outside hX hx).1
  one _ hx := (h.outside hX hx).2.1
  rest _ hx := (h.outside hX hx).2.2.1

#print axioms FourEdges.data
#print axioms FourEdges.outside
#print axioms FourEdges.positive_inner
end ContactProofs.PaperA
