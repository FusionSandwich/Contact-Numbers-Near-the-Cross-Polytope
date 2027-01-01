/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.QuadData
import ContactProofs.PaperA.ThreeSigns
import ContactProofs.PaperA.Remainder

/-! # Three pairs and one remaining critical component -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

open scoped RealInnerProductSpace
variable {d : ℕ} {Z O : Finset (E d)} {c x y : E d}

theorem five_edge_sizes (hc : OnSphere Z c) (ha : (criticalParts (N Z)).card = 4)
    (he : noncontacts Z = 5) :
    (∀ C ∈ criticalParts (N Z), C.card = 2) ∨
    (∃ C ∈ criticalParts (N Z), C.card = 3 ∧
      ∀ D ∈ criticalParts (N Z), D ≠ C → D.card = 2) := by
  let A := criticalParts (N Z)
  have hi : (∑ C ∈ A, (C.card - 1)) ≤ 5 :=
    (component_budget (X := Z) (A := A) (filter_subset _ _)).trans_eq he
  by_cases hp : ∀ C ∈ A, C.card = 2
  · exact Or.inl hp
  push Not at hp
  obtain ⟨C,hC,hne⟩ := hp
  have hh := hc.two_le hC
  have hn : (A.erase C).card = 3 := by
    rw [card_erase_of_mem hC]
    change A.card = 4 at ha
    omega
  have hlo : ∀ D ∈ A.erase C, 1 ≤ D.card - 1 := by
    intro D hD
    have := hc.two_le (mem_of_mem_erase hD)
    omega
  have hsum := sum_le_sum hlo
  have hs : (∑ _D ∈ A.erase C, (1 : ℕ)) = 3 := by simp [hn]
  rw [← add_sum_erase A (fun D => D.card - 1) hC] at hi
  have heq : (∑ _D ∈ A.erase C, (1 : ℕ)) = ∑ D ∈ A.erase C, (D.card - 1) := by omega
  refine Or.inr ⟨C,hC,by omega,?_⟩
  intro D hD hdc
  have hk := (sum_eq_sum_iff_of_le hlo).mp heq D (mem_erase.mpr ⟨hdc,hD⟩)
  omega


structure QuadFrame {d : ℕ} (Z : Finset (E d)) where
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
  D : Finset Z
  crit : D ∈ criticalParts (N Z)
  ad : A ≠ D
  bd : B ≠ D
  cd : C ≠ D
  parts : criticalParts (N Z) = {A,B,C,D}

namespace QuadFrame
open TripleSign
variable (F : QuadFrame Z)

def word (c x : E d) : TripleSign :=
  (decide (⟪ray c x,radial c F.i⟫ = 1), decide (⟪ray c x,radial c F.j⟫ = 1),
    decide (⟪ray c x,radial c F.k⟫ = 1))

def sumSigns (c : E d) (s : TripleSign) : E d :=
  value s.1 • radial c F.i + value s.2.1 • radial c F.j + value s.2.2 • radial c F.k

def residual (c x : E d) := ray c x - F.sumSigns c (F.word c x)


theorem make (H : QuadData Z O c) : Nonempty (QuadFrame Z) := by
  let L := criticalParts (N Z)
  have hsize : L.card = 4 := H.count
  have hex : ∃ D ∈ L, ∀ C ∈ L, C ≠ D → C.card = 2 := by
    rcases five_edge_sizes H.sphere H.count H.edges with h|⟨D,hd,_,hh⟩
    · obtain ⟨D,hd⟩ := card_pos.mp (show 0 < L.card by omega)
      exact ⟨D,hd,fun C hc _ => h C hc⟩
    · exact ⟨D,hd,hh⟩
  obtain ⟨D,hd,hp⟩ := hex
  obtain ⟨A,B,C,hab,hac,hbc,h⟩ := card_eq_three.mp
    (show (L.erase D).card = 3 by rw [card_erase_of_mem hd,hsize])
  obtain ⟨had,ha⟩ := mem_erase.mp (show A ∈ L.erase D by simp [h])
  obtain ⟨hbd,hb⟩ := mem_erase.mp (show B ∈ L.erase D by simp [h])
  obtain ⟨hcd,hc⟩ := mem_erase.mp (show C ∈ L.erase D by simp [h])
  have hdim := H.dim
  have ho := H.outside
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < O.card by omega)
  obtain ⟨i,hi,_⟩ := H.axis_at hx ha (hp _ ha had)
  obtain ⟨j,hj,_⟩ := H.axis_at hx hb (hp _ hb hbd)
  obtain ⟨k,hk,_⟩ := H.axis_at hx hc (hp _ hc hcd)
  refine ⟨⟨A,B,C,i,j,k,hi,hj,hk,hab,hac,hbc,D,hd,had,hbd,hcd,?_⟩⟩
  have he : insert D {A,B,C} = L := by rw [← h,insert_erase hd]
  change L = _
  rw [← he]
  ext l
  simp only [mem_insert,mem_singleton]
  tauto

theorem size (H : QuadData Z O c) : F.D.card = 2 ∨ F.D.card = 3 := by
  rcases five_edge_sizes H.sphere H.count H.edges with h|⟨D,_,he,hh⟩
  · exact Or.inl (h _ F.crit)
  by_cases h : F.D = D
  · exact Or.inr (by rw [h,he])
  · exact Or.inl (hh _ F.crit h)

variable (H : QuadData Z O c)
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


theorem other (x : E d) {l : Z} (ha : l ∉ F.A) (hb : l ∉ F.B) (hc : l ∉ F.C) :
    ⟪F.residual c x,radial c l⟫ = ⟪ray c x,radial c l⟫ := by
  have hi := H.sphere.radial_orth H.sep (mem_filter.mp F.a.crit).1 F.a.mem ha
  have hj := H.sphere.radial_orth H.sep (mem_filter.mp F.b.crit).1 F.b.mem hb
  have hk := H.sphere.radial_orth H.sep (mem_filter.mp F.f.crit).1 F.f.mem hc
  simp only [residual,sumSigns,inner_sub_left,inner_add_left,real_inner_smul_left,
    hi,hj,hk,mul_zero,add_zero,sub_zero]

theorem on_last (x : E d) {l : Z} (hl : l ∈ F.D) :
    ⟪F.residual c x,radial c l⟫ = ⟪ray c x,radial c l⟫ :=
  F.other H x (fun h => disjoint_left.mp (crit_disjoint F.a.crit F.crit F.ad) h hl)
    (fun h => disjoint_left.mp (crit_disjoint F.b.crit F.crit F.bd) h hl)
    (fun h => disjoint_left.mp (crit_disjoint F.f.crit F.crit F.cd) h hl)

end QuadFrame
#print axioms QuadFrame.make
#print axioms QuadFrame.normal

end ContactProofs.PaperA
