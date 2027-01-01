/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.QuadAnchors
import ContactProofs.PaperA.QuadProduct

/-! # The ray formula in the three-pair and path case -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA.QuadPlane

open scoped RealInnerProductSpace
variable {d : ℕ} {Z O : Finset (E d)} {c x y : E d}
variable {F : QuadFrame Z} (G : QuadPlane F c)

def expansion (x : E d) := G.l x • radial c G.p + G.r x • radial c G.q + F.anchorSum c

variable (H : QuadData Z O c)
include H

theorem expand (hx : x ∈ O) : F.residual c x = G.expansion x := by
  have horth {i : Z} {D : Finset Z} (hd : D ∈ criticalParts (N Z))
      (he : D ≠ F.D) (hi : i ∈ D) : ⟪G.expansion x,radial c i⟫ = 0 := by
    have h₁ := crit_orth H.sphere H.sep F.crit hd he.symm G.pm hi
    have h₂ := crit_orth H.sphere H.sep F.crit hd he.symm G.qm hi
    simp only [expansion,inner_add_left,real_inner_smul_left,h₁,h₂,mul_zero,add_zero,
      F.sum_orth H hd hi]
  have hp : ⟪F.residual c x,radial c G.p⟫ = ⟪G.expansion x,radial c G.p⟫ := by
    have hqp := (real_inner_comm _ _).trans G.orth
    rw [F.on_last H x G.pm]
    simp only [expansion,inner_add_left,real_inner_smul_left,H.sphere.radial_unit,
      F.sum_orth H F.crit G.pm,hqp,l,mul_one,mul_zero,add_zero]
  have hq : ⟪F.residual c x,radial c G.q⟫ = ⟪G.expansion x,radial c G.q⟫ := by
    rw [F.on_last H x G.qm]
    simp only [expansion,inner_add_left,real_inner_smul_left,H.sphere.radial_unit,
      F.sum_orth H F.crit G.qm,G.orth,r,mul_one,mul_zero,add_zero,zero_add]
  apply H.determine
  intro m
  obtain ⟨hi,hj,hk⟩ := F.normal H hx
  by_cases ha : m ∈ F.A
  · exact H.pair_test F.a ha (hi.trans (horth F.a.crit F.ad F.a.mem).symm)
  by_cases hb : m ∈ F.B
  · exact H.pair_test F.b hb (hj.trans (horth F.b.crit F.bd F.b.mem).symm)
  by_cases hc : m ∈ F.C
  · exact H.pair_test F.f hc (hk.trans (horth F.f.crit F.cd F.f.mem).symm)
  by_cases hd : m ∈ F.D
  · rw [G.triple,mem_insert,mem_insert,mem_singleton] at hd
    rcases hd with h|h|h
    · exact h.symm ▸ hp
    · exact h.symm ▸ hq
    · rw [h,G.mid]
      simp only [inner_neg_right,inner_add_right,real_inner_smul_right,hp,hq]
  have hm := F.anchor_mem.mpr ⟨ha,hb,hc,hd⟩
  rw [F.other H x ha hb hc,H.remaining F.parts hx ha hb hc hd]
  simp only [expansion,inner_add_left,real_inner_smul_left,F.anchor_value H G.singletons hm,
    F.anchor_orth H hm F.crit G.pm,F.anchor_orth H hm F.crit G.qm,mul_zero,zero_add]

theorem dot (hx : x ∈ O) (hy : y ∈ O) :
    ⟪ray c x,ray c y⟫ = (d:ℝ)-2+G.l x*G.l y+G.r x*G.r y -
      2*(TripleSign.flips (F.word c x) (F.word c y) : ℝ) := by
  have hn : F.D.card = 3 := card_eq_three.mpr ⟨_,_,_,G.pq,G.pk,G.qk,G.triple⟩
  rw [F.product H hx hy,G.expand H hx,expansion,inner_add_left,inner_add_left,
    real_inner_smul_left,real_inner_smul_left,F.anchor_inner H hn hy,
    real_inner_comm (ray c y) (radial c G.p), real_inner_comm (ray c y) (radial c G.q)]
  unfold l r
  ring

#print axioms expand
#print axioms dot

end ContactProofs.PaperA.QuadPlane
