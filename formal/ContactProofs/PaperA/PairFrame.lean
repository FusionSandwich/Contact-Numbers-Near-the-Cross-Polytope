/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.SectionData
import ContactProofs.PaperA.ThreeSigns

/-! # The common perpendicular part of the three-pair rays -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {Z O : Finset (E d)} {c x y : E d}

structure PairFrame {d : ℕ} (Z : Finset (E d)) where
  A : Finset Z
  B : Finset Z
  C : Finset Z
  i : Z
  j : Z
  k : Z
  a : PairAxis A i
  b : PairAxis B j
  f : PairAxis C k
  ab : A ≠ B
  ac : A ≠ C
  bc : B ≠ C
  parts : criticalParts (N Z) = {A,B,C}

namespace PairFrame
open TripleSign
variable (F : PairFrame Z)

def word (c x : E d) : TripleSign :=
  (decide (⟪ray c x,radial c F.i⟫ = 1), decide (⟪ray c x,radial c F.j⟫ = 1),
    decide (⟪ray c x,radial c F.k⟫ = 1))

def sumSigns (c : E d) (s : TripleSign) : E d :=
  value s.1 • radial c F.i + value s.2.1 • radial c F.j + value s.2.2 • radial c F.k

def residual (c x : E d) := ray c x - F.sumSigns c (F.word c x)

theorem choose_frame (H : SectionData Z O c)
    (hp : ∀ C ∈ criticalParts (N Z), C.card = 2) (hx : x ∈ O) :
    ∃ F : PairFrame Z, F.word c x = origin := by
  obtain ⟨A,B,C,hab,hac,hbc,h⟩ := card_eq_three.mp H.count
  have ha : A ∈ criticalParts (N Z) := by simp [h]
  have hb : B ∈ criticalParts (N Z) := by simp [h]
  have hc : C ∈ criticalParts (N Z) := by simp [h]
  obtain ⟨i,hi,hi'⟩ := H.axis_at hx ha (hp _ ha)
  obtain ⟨j,hj,hj'⟩ := H.axis_at hx hb (hp _ hb)
  obtain ⟨k,hk,hk'⟩ := H.axis_at hx hc (hp _ hc)
  refine ⟨⟨A,B,C,i,j,k,hi,hj,hk,hab,hac,hbc,h⟩,?_⟩
  simp [word,origin,hi',hj',hk']

variable (H : SectionData Z O c)
include H

theorem orth :
    ⟪radial c F.i,radial c F.j⟫ = 0 ∧ ⟪radial c F.i,radial c F.k⟫ = 0 ∧
      ⟪radial c F.j,radial c F.k⟫ = 0 :=
  ⟨crit_orth H.sphere H.sep F.a.crit F.b.crit F.ab F.a.mem F.b.mem,
   crit_orth H.sphere H.sep F.a.crit F.f.crit F.ac F.a.mem F.f.mem,
   crit_orth H.sphere H.sep F.b.crit F.f.crit F.bc F.b.mem F.f.mem⟩

theorem coords (hx : x ∈ O) :
    value (F.word c x).1 = ⟪ray c x,radial c F.i⟫ ∧
    value (F.word c x).2.1 = ⟪ray c x,radial c F.j⟫ ∧
    value (F.word c x).2.2 = ⟪ray c x,radial c F.k⟫ := by
  have get (a : ℝ) (ha : a = 1 ∨ a = -1) : value (decide (a = 1)) = a := by
    rcases ha with rfl | rfl <;> norm_num [value]
  exact ⟨get _ (H.sign F.a hx),get _ (H.sign F.b hx),get _ (H.sign F.f hx)⟩

theorem normal (hx : x ∈ O) :
    ⟪F.residual c x,radial c F.i⟫ = 0 ∧
    ⟪F.residual c x,radial c F.j⟫ = 0 ∧
    ⟪F.residual c x,radial c F.k⟫ = 0 := by
  obtain ⟨hij,hik,hjk⟩ := F.orth H
  obtain ⟨hi,hj,hk⟩ := F.coords H hx
  have hji := (real_inner_comm (radial c F.i) (radial c F.j)).trans hij
  have hki := (real_inner_comm (radial c F.i) (radial c F.k)).trans hik
  have hkj := (real_inner_comm (radial c F.j) (radial c F.k)).trans hjk
  simp only [residual,sumSigns,inner_sub_left,inner_add_left,real_inner_smul_left,
    H.sphere.radial_unit,hij,hik,hjk,hji,hki,hkj,hi,hj,hk,mul_one,mul_zero,zero_add,
    add_zero,sub_self,and_self]

theorem other (hx : x ∈ O) {l : Z} (ha : l ∉ F.A) (hb : l ∉ F.B) (hc : l ∉ F.C) :
    ⟪F.residual c x,radial c l⟫ = 1 := by
  have hi := H.sphere.radial_orth H.sep (mem_filter.mp F.a.crit).1 F.a.mem ha
  have hj := H.sphere.radial_orth H.sep (mem_filter.mp F.b.crit).1 F.b.mem hb
  have hk := H.sphere.radial_orth H.sep (mem_filter.mp F.f.crit).1 F.f.mem hc
  simp [residual,sumSigns,inner_sub_left,inner_add_left,real_inner_smul_left,
    hi,hj,hk,H.remaining F.parts hx ha hb hc]

/-- Every outside ray has the same component perpendicular to the pairs. -/
theorem common (hx : x ∈ O) (hy : y ∈ O) : F.residual c x = F.residual c y := by
  apply H.determine
  intro l
  obtain ⟨hi,hj,hk⟩ := F.normal H hx
  obtain ⟨hi',hj',hk'⟩ := F.normal H hy
  by_cases ha : l ∈ F.A
  · exact H.pair_test F.a ha (hi.trans hi'.symm)
  by_cases hb : l ∈ F.B
  · exact H.pair_test F.b hb (hj.trans hj'.symm)
  by_cases hc : l ∈ F.C
  · exact H.pair_test F.f hc (hk.trans hk'.symm)
  rw [F.other H hx ha hb hc,F.other H hy ha hb hc]

end PairFrame
#print axioms PairFrame.common
end ContactProofs.PaperA
