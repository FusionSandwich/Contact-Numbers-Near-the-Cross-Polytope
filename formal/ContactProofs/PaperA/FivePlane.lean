/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FiveChoices
import ContactProofs.PaperA.PathMiddle
import ContactProofs.PaperA.QuadInequality

/-! # The plane of each of the three paths at minimum width -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

open scoped RealInnerProductSpace
variable {d : ℕ} {X : Finset (E d)} {F : FinalStage X} {x y : E d}

theorem FinalStage.po_coord (hx : x ∈ F.PO) (i : F.Z) :
    dist x i.val = 1 ↔ ⟪ray F.c x,radial F.c i⟫ = 1 :=
  (ray_contact (F.pos (F.po_sub hx)) (F.sphere _ i.property)).2

structure FivePlane {d : ℕ} {X : Finset (E d)} (F : FinalStage X) (C : F.Cs) where
  p : F.Z
  q : F.Z
  k : F.Z
  triple : C.val = {p,q,k}
  pq : p ≠ q
  pk : p ≠ k
  qk : q ≠ k
  orth : ⟪radial F.c p,radial F.c q⟫ = 0
  u : ℝ
  v : ℝ
  up : 0 < u
  vp : 0 < v
  eqn : u^2 + v^2 = 1
  mid : radial F.c k = -(u • radial F.c p + v • radial F.c q)

namespace FivePlane

theorem make (hw : F.w+6 = d) (C : F.Cs) : Nonempty (FivePlane F C) := by
  obtain ⟨hn,he,_⟩ := (F.five_structure hw).2.2 C.val C.property
  have hh : ∃ p ∈ C.val, ∃ q ∈ C.val, p ≠ q ∧ dist p.val q.val = 1 := by
    have hpos : 0 < contacts (partPoints C.val) := by
      unfold noncontacts at he
      rw [card_partPoints,hn,show Nat.choose 3 2 = 3 by decide] at he
      omega
    unfold contacts at hpos
    obtain ⟨⟨x,y⟩,hxy⟩ := card_pos.mp (Nat.pos_of_ne_zero (by
      intro h
      rw [h] at hpos
      omega) : 0 < ((partPoints C.val).offDiag.filter (fun t => dist t.1 t.2 = 1)).card)
    obtain ⟨hm,hd⟩ := mem_filter.mp hxy
    obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hm
    change x ∈ partPoints C.val at hx
    change y ∈ partPoints C.val at hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    exact ⟨p,hp,q,hq,fun h => hne (congrArg (fun t : F.Z => t.val) h),hd⟩
  obtain ⟨p,hp,q,hq,hpq,ht⟩ := hh
  obtain ⟨k,hpk,hqk,hk⟩ := triple_middle hn hp hq hpq
  have ho : ⟪radial F.c p,radial F.c q⟫ = 0 := by
    rw [F.sphere.radial_inner,ht,one_pow,sub_self]
  have hmem : ({p,q,k} : Finset F.Z) ∈ criticalParts (N F.Z) := by
    rw [← hk]
    exact C.property
  obtain ⟨u,v,hu,hv,huv,hm⟩ := F.sphere.middle F.sep_Z hmem hpq hpk hqk ho
  exact ⟨⟨p,q,k,hk,hpq,hpk,hqk,ho,u,v,hu,hv,huv,hm⟩⟩

variable {C : F.Cs} (G : FivePlane F C)

def l (x : E d) := ⟪ray F.c x,radial F.c G.p⟫
def r (x : E d) := ⟪ray F.c x,radial F.c G.q⟫
def point (x : E d) := (G.l x,G.r x)

theorem pm : G.p ∈ C.val := by simp [G.triple]
theorem qm : G.q ∈ C.val := by simp [G.triple]
theorem km : G.k ∈ C.val := by simp [G.triple]

theorem alternatives (hw : F.w+6 = d) (hx : x ∈ F.PO) :
    (G.l x = 1 ∧ G.r x = 1) ∨
    (G.l x = -(1+G.v)/G.u ∧ G.r x = 1) ∨
    (G.l x = 1 ∧ G.r x = -(1+G.u)/G.v) := by
  obtain ⟨m,⟨hm,_⟩,hu⟩ := FinalStage.five_choice hw hx C.property
  have ht {i : F.Z} (hi : i ∈ C.val) (hn : i ≠ m) : ⟪ray F.c x,radial F.c i⟫ = 1 := by
    apply (FinalStage.po_coord hx i).mp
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



end FivePlane
#print axioms FivePlane.make
#print axioms FivePlane.alternatives

end ContactProofs.PaperA
