/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.PathFrame

/-! # The two path coordinates and the two free signs -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA.PathFrame

variable {d : ℕ} {Z O : Finset (E d)} {c x y : E d}
variable (F : PathFrame Z c)

def s (x : E d) := ⟪ray c x,radial c F.i⟫
def t (x : E d) := ⟪ray c x,radial c F.j⟫
def l (x : E d) := ⟪ray c x,radial c F.p⟫
def r (x : E d) := ⟪ray c x,radial c F.q⟫

def expansion (x : E d) :=
  F.s x • radial c F.i + F.t x • radial c F.j +
    F.l x • radial c F.p + F.r x • radial c F.q + F.singles

variable (H : SectionData Z O c)
include H

theorem expand (hx : x ∈ O) : ray c x = F.expansion x := by
  have hij := crit_orth H.sphere H.sep F.a.crit F.b.crit F.ab F.a.mem F.b.mem
  have hip := crit_orth H.sphere H.sep F.a.crit F.crit F.ac F.a.mem F.pm
  have hiq := crit_orth H.sphere H.sep F.a.crit F.crit F.ac F.a.mem F.qm
  have hjp := crit_orth H.sphere H.sep F.b.crit F.crit F.bc F.b.mem F.pm
  have hjq := crit_orth H.sphere H.sep F.b.crit F.crit F.bc F.b.mem F.qm
  have rev {u v : E d} (h : ⟪u,v⟫ = 0) : ⟪v,u⟫ = 0 := (real_inner_comm _ _).trans h
  -- The earlier fifth build left norm squares, while radial_unit is written
  -- as a self-inner-product identity. Explicitly supply both forms.
  have hunit (z : Z) : ‖radial c z‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    exact H.sphere.radial_unit z
  have h₀ : ⟪ray c x,radial c F.i⟫ = ⟪F.expansion x,radial c F.i⟫ := by
    simp only [expansion,inner_add_left,real_inner_smul_left,H.sphere.radial_unit,hunit,
      mul_one,mul_zero,zero_add,add_zero,
      F.singles_orth H F.a.crit F.a.mem,rev hij,rev hip,rev hiq,s]
  have h₁ : ⟪ray c x,radial c F.j⟫ = ⟪F.expansion x,radial c F.j⟫ := by
    simp only [expansion,inner_add_left,real_inner_smul_left,H.sphere.radial_unit,hunit,
      mul_one,mul_zero,zero_add,add_zero,
      F.singles_orth H F.b.crit F.b.mem,hij,rev hjp,rev hjq,t]
  have h₂ : ⟪ray c x,radial c F.p⟫ = ⟪F.expansion x,radial c F.p⟫ := by
    simp only [expansion,inner_add_left,real_inner_smul_left,H.sphere.radial_unit,hunit,
      mul_one,mul_zero,zero_add,add_zero,
      F.singles_orth H F.crit F.pm,hip,hjp,rev F.orth,l]
  have h₃ : ⟪ray c x,radial c F.q⟫ = ⟪F.expansion x,radial c F.q⟫ := by
    simp only [expansion,inner_add_left,real_inner_smul_left,H.sphere.radial_unit,hunit,
      mul_one,mul_zero,zero_add,add_zero,
      F.singles_orth H F.crit F.qm,hiq,hjq,F.orth,r]
  apply H.determine
  intro m
  by_cases ha : m ∈ F.A
  · exact H.pair_test F.a ha h₀
  by_cases hb : m ∈ F.B
  · exact H.pair_test F.b hb h₁
  by_cases hc : m ∈ F.C
  · rw [F.triple,mem_insert,mem_insert,mem_singleton] at hc
    rcases hc with he|he|he
    · rwa [he]
    · rwa [he]
    · rw [he,F.mid,inner_neg_right,inner_neg_right,inner_add_right,inner_add_right,
        real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,
        h₂,h₃]
  have hm : m ∈ F.rest := remainder_mem.mpr ⟨ha,hb,hc⟩
  have h (D : Finset Z) (hd : D ∈ criticalParts (N Z)) {j : Z} (hj : j ∈ D) :
      ⟪radial c j,radial c m⟫ = 0 :=
    remainder_orth H.sphere H.sep F.parts hm hd hj
  simp [expansion,inner_add_left,real_inner_smul_left,F.singles_one H hm,
    h _ F.a.crit F.a.mem,h _ F.b.crit F.b.mem,h _ F.crit F.pm,h _ F.crit F.qm,
    H.remaining F.parts hx ha hb hc]

theorem dot (hx : x ∈ O) (hy : y ∈ O) :
    ⟪ray c x,ray c y⟫ = F.s x * F.s y + F.t x * F.t y +
      F.l x * F.l y + F.r x * F.r y + ((d : ℝ) - 4) := by
  conv_lhs => lhs; rw [F.expand H hx]
  simp only [expansion,inner_add_left,real_inner_smul_left,F.singles_dot H hy,s,t,l,r,
    real_inner_comm (ray c y) (radial c F.i),real_inner_comm (ray c y) (radial c F.j),
    real_inner_comm (ray c y) (radial c F.p),real_inner_comm (ray c y) (radial c F.q)]

theorem square (hx : x ∈ O) : ‖ray c x‖^2 = (d : ℝ) - 2 + F.l x ^ 2 + F.r x ^ 2 := by
  have hs : F.s x = 1 ∨ F.s x = -1 := H.sign F.a hx
  have ht : F.t x = 1 ∨ F.t x = -1 := H.sign F.b hx
  rw [← real_inner_self_eq_norm_sq,F.dot H hx hx]
  rcases hs with hs|hs <;> rcases ht with ht|ht <;> rw [hs,ht] <;> ring

/-- The three choices for the missed vertex of the path. -/
theorem alternatives (hx : x ∈ O) :
    (F.l x = 1 ∧ F.r x = 1) ∨
    (F.l x = -(1+F.v)/F.u ∧ F.r x = 1) ∨
    (F.l x = 1 ∧ F.r x = -(1+F.u)/F.v) := by
  obtain ⟨m,⟨hm,_⟩,hu⟩ := H.one _ hx _ F.crit
  have ht {i : Z} (hi : i ∈ F.C) (hn : i ≠ m) : ⟪ray c x,radial c i⟫ = 1 := by
    apply (H.coord hx _).mp
    by_contra h
    exact hn (hu i ⟨hi,h⟩)
  have middle (hn : F.k ≠ m) : -(F.u * F.l x + F.v * F.r x) = 1 := by
    have h := ht F.km hn
    rw [F.mid,inner_neg_right,inner_add_right,real_inner_smul_right,real_inner_smul_right] at h
    exact h
  rw [F.triple,mem_insert,mem_insert,mem_singleton] at hm
  rcases hm with h|h|h
  · subst m
    have he : F.r x = 1 := ht F.qm (Ne.symm F.pq)
    have hi := middle (Ne.symm F.pk)
    rw [he] at hi
    exact Or.inr (Or.inl ⟨(eq_div_iff F.up.ne').mpr (by linarith),he⟩)
  · subst m
    have he : F.l x = 1 := ht F.pm F.pq
    have hi := middle (Ne.symm F.qk)
    rw [he] at hi
    exact Or.inr (Or.inr ⟨he,(eq_div_iff F.vp.ne').mpr (by linarith)⟩)
  · subst m
    exact Or.inl ⟨ht F.pm F.pk, ht F.qm F.qk⟩

#print axioms dot
#print axioms alternatives
end ContactProofs.PaperA.PathFrame
