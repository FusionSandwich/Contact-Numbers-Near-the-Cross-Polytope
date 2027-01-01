/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FiveChoices

/-! # The fixed part of the rays with at most one anchor -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

open scoped RealInnerProductSpace
variable {d : ℕ} {X : Finset (E d)} {F : FinalStage X} {x y : E d}

namespace FinalStage

variable (G : FinalStage X)
def baseRay := ∑ z ∈ G.W, Real.sqrt 2 • (z-G.c)

theorem few_anchors (hw : F.w+6 = d) : F.W.card ≤ 1 := by
  have hd := F.dim
  rw [F.anchor_size]
  omega

set_option maxHeartbeats 1600000 in
theorem base_orth {i : G.Z} {C : Finset G.Z} (hc : C ∈ G.Cs) (hi : i ∈ C) :
    ⟪G.baseRay,radial G.c i⟫ = 0 := by
  rw [baseRay,sum_inner]
  refine sum_eq_zero fun z hz => ?_
  let j : G.Z := ⟨z,G.anchors hz⟩
  have hj : j ∉ C := by
    intro h
    have h' : z ∈ partPoints C := (mem_partPoints j).mpr h
    exact (mem_sdiff.mp hz).2 (G.inside hc h')
  have hcc : C ∈ components (N G.Z) := (mem_filter.mp hc).1
  have h : ⟪radial G.c i,radial G.c j⟫ = 0 := by
    have := G.sphere.radial_orth G.sep_Z hcc hi hj
    exact this
  have h2 : ⟪radial G.c j,radial G.c i⟫ = 0 := by rw [real_inner_comm]; exact h
  exact h2

theorem base_one (hw : F.w+6 = d) {i : F.Z} (hi : i.val ∈ F.W) :
    ⟪F.baseRay,radial F.c i⟫ = 1 := by
  rw [baseRay,sum_inner,sum_eq_single_of_mem i.val hi]
  · exact F.sphere.radial_unit i
  intro j hj hne
  exact (hne (card_le_one.mp (few_anchors hw) j hj i.val hi)).elim

theorem base_value (hx : x ∈ G.O) : ⟪G.baseRay,ray G.c x⟫ = (G.w : ℝ) := by
  rw [baseRay,sum_inner]
  calc
    _ = ∑ _z ∈ G.W, (1:ℝ) := by
      refine sum_congr rfl fun z hz => ?_
      exact (real_inner_comm _ _).trans
        ((ray_contact (G.pos hx) (G.sphere z (G.anchors hz))).2.mp (G.touch_anchor hx hz))
    _ = _ := by simp [G.anchor_size]

end FinalStage
#print axioms FinalStage.base_value

end ContactProofs.PaperA
