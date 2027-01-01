/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.QuadEdges
import ContactProofs.PaperA.PathMiddle

/-! # Plane coordinates of the critical triple -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

open scoped RealInnerProductSpace
variable {d : ℕ} {Z O : Finset (E d)} {c x y : E d}

structure QuadPlane {d : ℕ} {Z : Finset (E d)} (F : QuadFrame Z) (c : E d) where
  p : Z
  q : Z
  k : Z
  triple : F.D = {p,q,k}
  pq : p ≠ q
  pk : p ≠ k
  qk : q ≠ k
  orth : ⟪radial c p,radial c q⟫ = 0
  u : ℝ
  v : ℝ
  up : 0 < u
  vp : 0 < v
  eqn : u^2 + v^2 = 1
  mid : radial c k = -(u • radial c p + v • radial c q)
  singletons : AllTouch (partPoints F.anchors)

namespace QuadPlane
variable {F : QuadFrame Z} (G : QuadPlane F c)

theorem make (F : QuadFrame Z) (H : QuadData Z O c) (hn : F.D.card = 3) :
    Nonempty (QuadPlane F c) := by
  obtain ⟨⟨p,hp,q,hq,hpq,ht⟩,hs⟩ := F.path_edges H hn
  obtain ⟨k,hpk,hqk,hk⟩ := triple_middle hn hp hq hpq
  have hort : ⟪radial c p,radial c q⟫ = 0 := by rw [H.sphere.radial_inner,ht,one_pow,sub_self]
  have hmem : ({p,q,k} : Finset Z) ∈ criticalParts (N Z) := by rw [← hk]; exact F.crit
  obtain ⟨u,v,hu,hv,huv,hmid⟩ := H.sphere.middle H.sep hmem hpq hpk hqk hort
  exact ⟨⟨p,q,k,hk,hpq,hpk,hqk,hort,u,v,hu,hv,huv,hmid,hs⟩⟩

def l (x : E d) := ⟪ray c x,radial c G.p⟫
def r (x : E d) := ⟪ray c x,radial c G.q⟫
def point (x : E d) := (G.l x,G.r x)

theorem pm : G.p ∈ F.D := by simp [G.triple]
theorem qm : G.q ∈ F.D := by simp [G.triple]
theorem km : G.k ∈ F.D := by simp [G.triple]

variable (H : QuadData Z O c)
include H

theorem alternatives (hx : x ∈ O) :
    (G.l x = 1 ∧ G.r x = 1) ∨
    (G.l x = -(1+G.v)/G.u ∧ G.r x = 1) ∨
    (G.l x = 1 ∧ G.r x = -(1+G.u)/G.v) := by
  obtain ⟨m,⟨hm,_⟩,hu⟩ := H.one _ hx _ F.crit
  have ht {i : Z} (hi : i ∈ F.D) (hn : i ≠ m) : ⟪ray c x,radial c i⟫ = 1 := by
    apply (H.coord hx _).mp
    by_contra h
    exact hn (hu i ⟨hi,h⟩)
  have middle (hn : G.k ≠ m) : -(G.u * G.l x + G.v * G.r x) = 1 := by
    have h := ht G.km hn
    rw [G.mid,inner_neg_right,inner_add_right,real_inner_smul_right,real_inner_smul_right] at h
    exact h
  rw [G.triple,mem_insert,mem_insert,mem_singleton] at hm
  rcases hm with h|h|h
  · subst m
    have he : G.r x = 1 := ht G.qm (Ne.symm G.pq)
    have hi := middle (Ne.symm G.pk)
    rw [he] at hi
    exact Or.inr (Or.inl ⟨(eq_div_iff G.up.ne').mpr (by linarith),he⟩)
  · subst m
    have he : G.l x = 1 := ht G.pm G.pq
    have hi := middle (Ne.symm G.qk)
    rw [he] at hi
    exact Or.inr (Or.inr ⟨he,(eq_div_iff G.vp.ne').mpr (by linarith)⟩)
  · subst m
    exact Or.inl ⟨ht G.pm G.pk, ht G.qm G.qk⟩


end QuadPlane
#print axioms QuadPlane.make
#print axioms QuadPlane.alternatives

end ContactProofs.PaperA
