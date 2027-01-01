/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.QuadPlane

/-! # The fixed coordinates outside the four critical components -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA.QuadFrame

open scoped RealInnerProductSpace
variable {d : ℕ} {Z O : Finset (E d)} {c x y : E d}
variable (F : QuadFrame Z)

def anchorSum (c : E d) := ∑ i ∈ F.anchors, radial c i

variable (H : QuadData Z O c)
include H

theorem anchor_orth {i : Z} (hi : i ∈ F.anchors)
    {D : Finset Z} (hd : D ∈ criticalParts (N Z)) {j : Z} (hj : j ∈ D) :
    ⟪radial c j,radial c i⟫ = 0 := by
  apply H.sphere.radial_orth H.sep (mem_filter.mp hd).1 hj
  obtain ⟨ha,hb,hc,he⟩ := F.anchor_mem.mp hi
  rw [F.parts,mem_insert,mem_insert,mem_insert,mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl <;> assumption

theorem sum_orth {D : Finset Z} (hd : D ∈ criticalParts (N Z)) {j : Z} (hj : j ∈ D) :
    ⟪F.anchorSum c,radial c j⟫ = 0 := by
  rw [anchorSum,sum_inner]
  exact sum_eq_zero fun i hi => (real_inner_comm _ _).trans (F.anchor_orth H hi hd hj)

theorem anchor_value (ha : AllTouch (partPoints F.anchors))
    {i : Z} (hi : i ∈ F.anchors) : ⟪F.anchorSum c,radial c i⟫ = 1 := by
  rw [anchorSum,sum_inner,sum_eq_single_of_mem i hi]
  · exact H.sphere.radial_unit i
  intro j hj hne
  have he := ha _ ((mem_partPoints j).mpr hj) _ ((mem_partPoints i).mpr hi)
    (Subtype.val_injective.ne hne)
  rw [H.sphere.radial_inner,he,one_pow,sub_self]

theorem anchor_inner (hn : F.D.card = 3) (hx : x ∈ O) :
    ⟪F.anchorSum c,ray c x⟫ = (d:ℝ)-5 := by
  rw [anchorSum,sum_inner,← F.anchor_count H hn]
  calc
    _ = ∑ _i ∈ F.anchors, (1:ℝ) := by
      apply sum_congr rfl
      intro i hi
      obtain ⟨ha,hb,hc,hd⟩ := F.anchor_mem.mp hi
      exact (real_inner_comm _ _).trans (H.remaining F.parts hx ha hb hc hd)
    _ = _ := by simp

#print axioms anchor_inner

end ContactProofs.PaperA.QuadFrame
