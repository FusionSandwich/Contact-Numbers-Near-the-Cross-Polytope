/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FivePlane

/-! # Inner products contributed by each path -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

open scoped RealInnerProductSpace
variable {d : ℕ} {X : Finset (E d)} {F : FinalStage X} {x y : E d}

variable {C : F.Cs} (G : FivePlane F C)

namespace FivePlane

def proj (x : E d) := G.l x • radial F.c G.p + G.r x • radial F.c G.q

theorem on_plane {i : F.Z} (hi : i ∈ C.val) (x : E d) :
    ⟪G.proj x,radial F.c i⟫ = ⟪ray F.c x,radial F.c i⟫ := by
  have hqp := (real_inner_comm _ _).trans G.orth
  have hp : ⟪G.proj x,radial F.c G.p⟫ = ⟪ray F.c x,radial F.c G.p⟫ := by
    simp only [proj,inner_add_left,real_inner_smul_left,hqp,F.sphere.radial_unit,
      l,mul_zero,mul_one,add_zero]
  have hq : ⟪G.proj x,radial F.c G.q⟫ = ⟪ray F.c x,radial F.c G.q⟫ := by
    simp only [proj,inner_add_left,real_inner_smul_left,G.orth,F.sphere.radial_unit,
      r,mul_zero,mul_one,zero_add]
  rw [G.triple,mem_insert,mem_insert,mem_singleton] at hi
  rcases hi with h|h|h
  · rwa [h]
  · rwa [h]
  · rw [h,G.mid]
    simp only [inner_neg_right,inner_add_right,real_inner_smul_right,hp,hq]

theorem off_plane {i : F.Z} (hi : i ∉ C.val) (x : E d) :
    ⟪G.proj x,radial F.c i⟫ = 0 := by
  have h := (mem_filter.mp C.property).1
  have hp := F.sphere.radial_orth F.sep_Z h G.pm hi
  have hq := F.sphere.radial_orth F.sep_Z h G.qm hi
  simp only [proj,inner_add_left,real_inner_smul_left,hp,hq,mul_zero,add_zero]

theorem dot (x y : E d) :
    ⟪G.proj x,ray F.c y⟫ = G.l x * G.l y + G.r x * G.r y := by
  rw [proj,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_comm (ray F.c y) (radial F.c G.p),real_inner_comm (ray F.c y) (radial F.c G.q)]
  try rfl

theorem two (hw : F.w+6 = d) (hx : x ∈ F.PO) : 2 ≤ ⟪G.proj x,ray F.c x⟫ := by
  have ha := path_ratio G.up G.vp G.eqn
  have hb := path_ratio G.vp G.up (by linarith only [G.eqn])
  rw [G.dot]
  rcases G.alternatives hw hx with ⟨h,k⟩|⟨h,k⟩|⟨h,k⟩
  · rw [h,k]; norm_num
  · rw [k]; nlinarith only [h.trans_lt ha]
  · rw [h]; nlinarith only [k.trans_lt hb]

theorem different (hw : F.w+6 = d) (hx : x ∈ F.PO) (hy : y ∈ F.PO)
    (h : ∀ i ∈ C.val, dist x i.val ≠ 1 → dist y i.val = 1) :
    ⟪G.proj x,ray F.c y⟫ < 0 := by
  rw [G.dot]
  refine path_dot_neg (path_ratio G.up G.vp G.eqn)
    (path_ratio G.vp G.up (by linarith only [G.eqn]))
    (G.alternatives hw hx) (G.alternatives hw hy) ?_
  intro he
  have hp : G.proj x = G.proj y := by
    rw [proj,proj,(Prod.mk.inj he).1,(Prod.mk.inj he).2]
  obtain ⟨i,⟨hi,hx'⟩,_⟩ := FinalStage.five_choice hw hx C.property
  apply hx'
  rw [FinalStage.po_coord hx i,← G.on_plane hi,hp,G.on_plane hi]
  exact (FinalStage.po_coord hy i).mp (h _ hi hx')

end FivePlane
#print axioms FivePlane.two
#print axioms FivePlane.different

end ContactProofs.PaperA
