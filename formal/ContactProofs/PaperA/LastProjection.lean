/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.LastAxes

/-! # The common perpendicular projection in the last width row -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

open scoped RealInnerProductSpace
open TripleSign
variable {d : ℕ} {X : Finset (E d)} {F : FinalStage X} {x y : E d}
namespace LastAxes
variable (G : LastAxes F)

def proj (x : E d) : E d :=
  F.axisVal x G.frame.i • radial F.c G.frame.i +
  F.axisVal x G.frame.j • radial F.c G.frame.j +
  F.axisVal x G.frame.k • radial F.c G.frame.k

def rem (x : E d) : E d := ray F.c x - G.proj x

theorem normal (x : E d) :
    ⟪G.rem x,radial F.c G.frame.i⟫ = 0 ∧
    ⟪G.rem x,radial F.c G.frame.j⟫ = 0 ∧
    ⟪G.rem x,radial F.c G.frame.k⟫ = 0 := by
  let L := G.frame
  have hij := crit_orth F.sphere F.sep_Z L.a.crit L.b.crit L.ab L.a.mem L.b.mem
  have hik := crit_orth F.sphere F.sep_Z L.a.crit L.f.crit L.ac L.a.mem L.f.mem
  have hjk := crit_orth F.sphere F.sep_Z L.b.crit L.f.crit L.bc L.b.mem L.f.mem
  have hji := (real_inner_comm (radial F.c L.i) (radial F.c L.j)).trans hij
  have hki := (real_inner_comm (radial F.c L.i) (radial F.c L.k)).trans hik
  have hkj := (real_inner_comm (radial F.c L.j) (radial F.c L.k)).trans hjk
  dsimp only [L] at hij hik hjk hji hki hkj
  simp only [rem,proj,FinalStage.axisVal,inner_sub_left,inner_add_left,real_inner_smul_left,
    F.sphere.radial_unit,hij,hik,hjk,hji,hki,hkj,mul_one,mul_zero,zero_add,add_zero,
    sub_self,and_self]

theorem anchor (hx : x ∈ F.O) {l : F.Z} (ha : l ∉ G.frame.A)
    (hb : l ∉ G.frame.B) (hc : l ∉ G.frame.C) : ⟪G.rem x,radial F.c l⟫ = 1 := by
  have hw : l.val ∈ F.W := by
    by_contra hn
    have hl : l.val ∈ (criticalParts (N F.Z)).biUnion partPoints := by
      rw [G.cover]
      exact mem_sdiff.mpr ⟨l.property,hn⟩
    obtain ⟨C,hC,h⟩ := mem_biUnion.mp hl
    rw [G.frame.parts,mem_insert,mem_insert,mem_singleton] at hC
    have ht := (mem_partPoints l).mp h
    rcases hC with rfl|rfl|rfl
    · exact ha ht
    · exact hb ht
    · exact hc ht
  have hi := F.sphere.radial_orth F.sep_Z (mem_filter.mp G.frame.a.crit).1 G.frame.a.mem ha
  have hj := F.sphere.radial_orth F.sep_Z (mem_filter.mp G.frame.b.crit).1 G.frame.b.mem hb
  have hk := F.sphere.radial_orth F.sep_Z (mem_filter.mp G.frame.f.crit).1 G.frame.f.mem hc
  have he : ⟪ray F.c x,radial F.c l⟫ = 1 :=
    (FinalStage.axis_upper hx l).2.mp (F.touch_anchor hx hw)
  simp only [rem,proj,inner_sub_left,inner_add_left,real_inner_smul_left,
    hi,hj,hk,he,mul_zero,add_zero,sub_zero]

theorem common (hx : x ∈ F.O) (hy : y ∈ F.O) : G.rem x = G.rem y := by
  apply F.sphere.determine F.sep_Z (by rw [F.count,F.section_size])
  intro l
  have test {A : Finset F.Z} {i : F.Z} (ha : PairAxis A i) (hl : l ∈ A)
      (h : ⟪G.rem x,radial F.c i⟫ = ⟪G.rem y,radial F.c i⟫) :
      ⟪G.rem x,radial F.c l⟫ = ⟪G.rem y,radial F.c l⟫ := by
    obtain ⟨j,_,ha,hj⟩ := FinalStage.axis_mate (F := F) ha
    rw [ha,mem_insert,mem_singleton] at hl
    rcases hl with hl|hl
    · rwa [hl]
    · rw [hl,hj,inner_neg_right,inner_neg_right,h]
  obtain ⟨hi,hj,hk⟩ := G.normal x
  obtain ⟨hi',hj',hk'⟩ := G.normal y
  by_cases ha : l ∈ G.frame.A
  · exact test G.frame.a ha (hi.trans hi'.symm)
  by_cases hb : l ∈ G.frame.B
  · exact test G.frame.b hb (hj.trans hj'.symm)
  by_cases hc : l ∈ G.frame.C
  · exact test G.frame.f hc (hk.trans hk'.symm)
  rw [G.anchor hx ha hb hc,G.anchor hy ha hb hc]

theorem orth (x y : E d) : ⟪G.rem x,G.proj y⟫ = 0 := by
  obtain ⟨hi,hj,hk⟩ := G.normal x
  simp only [proj,inner_add_right,real_inner_smul_right,hi,hj,hk,mul_zero,add_zero]

theorem split_inner (hx : x ∈ F.O) (hy : y ∈ F.O) :
    ⟪ray F.c x,ray F.c y⟫ = ‖G.rem x‖^2 + ⟪G.proj x,G.proj y⟫ := by
  have h (z : E d) : ray F.c z = G.rem z + G.proj z := (sub_add_cancel _ _).symm
  rw [h x,h y,inner_add_left,inner_add_right,inner_add_right,
    real_inner_comm (G.rem y) (G.proj x),G.orth,G.orth,← G.common hx hy,
    real_inner_self_eq_norm_sq,zero_add,add_zero]

end LastAxes
#print axioms LastAxes.common
#print axioms LastAxes.split_inner

end ContactProofs.PaperA
