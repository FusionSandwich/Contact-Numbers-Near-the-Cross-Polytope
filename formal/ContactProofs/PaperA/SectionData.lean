/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.SectionSpan
import ContactProofs.PaperA.Outside

/-! # Incidences of the critical components and the outside simplex -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

/-- Geometric data used after the four-edge reduction of Theorem `th:contain`. -/
structure SectionData {d : ℕ} (Z O : Finset (E d)) (c : E d) : Prop where
  dim : d = 5 ∨ d = 6
  sphere : OnSphere Z c
  sep : Separated Z
  size : Z.card = d + 3
  edges : noncontacts Z = 4
  count : (criticalParts (N Z)).card = 3
  outside : O.card = d - 1
  touch : ∀ x ∈ O, ∀ y ∈ O, x ≠ y → dist x y = 1
  pos : ∀ x ∈ O, 0 < excess c x
  one : ∀ x ∈ O, ∀ C ∈ criticalParts (N Z), ∃! i : Z, i ∈ C ∧ dist x i.val ≠ 1
  rest : ∀ x ∈ O, ∀ i : Z, piece (N Z) i ∉ criticalParts (N Z) → dist x i.val = 1

variable {d : ℕ} {Z O : Finset (E d)} {c x y : E d} {A B C : Finset Z}

theorem crit_disjoint (ha : A ∈ criticalParts (N Z)) (hb : B ∈ criticalParts (N Z))
    (hne : A ≠ B) : Disjoint A B :=
  components_disjoint (mem_filter.mp ha).1 (mem_filter.mp hb).1 hne

theorem crit_orth (hc : OnSphere Z c) (hZ : Separated Z)
    (ha : A ∈ criticalParts (N Z)) (hb : B ∈ criticalParts (N Z))
    (hne : A ≠ B) {i j : Z} (hi : i ∈ A) (hj : j ∈ B) :
    ⟪radial c i,radial c j⟫ = 0 :=
  hc.radial_orth hZ (mem_filter.mp ha).1 hi
    (fun h => disjoint_left.mp (crit_disjoint ha hb hne) h hj)

/-- A chosen representative of a critical pair. -/
structure PairAxis {d : ℕ} {Z : Finset (E d)} (A : Finset Z) (i : Z) : Prop where
  crit : A ∈ criticalParts (N Z)
  mem : i ∈ A
  mate : ∃ j : Z, i ≠ j ∧ A = {i,j}

namespace SectionData
variable (H : SectionData Z O c)
include H

theorem determine {u v : E d} (h : ∀ i : Z, ⟪u,radial c i⟫ = ⟪v,radial c i⟫) :
    u = v := H.sphere.determine H.sep (by rw [H.count,H.size]) h

theorem coord (hx : x ∈ O) (i : Z) :
    dist x i.val = 1 ↔ ⟪ray c x,radial c i⟫ = 1 :=
  (ray_contact (H.pos x hx) (H.sphere _ i.property)).2

theorem axis_at (hx : x ∈ O) (hA : A ∈ criticalParts (N Z)) (ha : A.card = 2) :
    ∃ i : Z, PairAxis A i ∧ ⟪ray c x,radial c i⟫ = 1 := by
  obtain ⟨i,j,hij,he⟩ := card_eq_two.mp ha
  by_cases hi : dist x i.val = 1
  · exact ⟨i,⟨hA,by simp [he],j,hij,he⟩,(H.coord hx i).mp hi⟩
  obtain ⟨k,_,hu⟩ := H.one x hx A hA
  have hj : dist x j.val = 1 := by
    by_contra h
    exact hij ((hu i ⟨by simp [he],hi⟩).trans (hu j ⟨by simp [he],h⟩).symm)
  exact ⟨j,⟨hA,by simp [he],i,Ne.symm hij,by rw [he,pair_comm]⟩,(H.coord hx j).mp hj⟩

theorem opposite {i : Z} (ha : PairAxis A i) :
    ∃ j ∈ A, radial c j = -radial c i := by
  obtain ⟨j,hn,hj⟩ := ha.mate
  have hp := ha.crit
  rw [hj] at hp
  exact ⟨j,by simp [hj],by rw [radial,radial,H.sphere.antipodal H.sep hn hp,smul_neg]⟩

theorem sign {i : Z} (ha : PairAxis A i) (hx : x ∈ O) :
    ⟪ray c x,radial c i⟫ = 1 ∨ ⟪ray c x,radial c i⟫ = -1 := by
  obtain ⟨j,hn,hj⟩ := ha.mate
  have hp := ha.crit
  rw [hj] at hp
  by_cases hi : dist x i.val = 1
  · exact Or.inl ((H.coord hx i).mp hi)
  obtain ⟨k,_,hu⟩ := H.one x hx A ha.crit
  have ht : dist x j.val = 1 := by
    by_contra h
    exact hn ((hu i ⟨ha.mem,hi⟩).trans (hu j ⟨by simp [hj],h⟩).symm)
  have he := (H.coord hx j).mp ht
  have hm : radial c j = -radial c i := by
    rw [radial,radial,H.sphere.antipodal H.sep hn hp,smul_neg]
  rw [hm,inner_neg_right] at he
  exact Or.inr (by linarith)

/-- To test equality of two vectors on a pair, one endpoint suffices. -/
theorem pair_test {i j : Z} (ha : PairAxis A i) (hj : j ∈ A) {u v : E d}
    (he : ⟪u,radial c i⟫ = ⟪v,radial c i⟫) : ⟪u,radial c j⟫ = ⟪v,radial c j⟫ := by
  obtain ⟨k,hn,hk⟩ := ha.mate
  have hp := ha.crit
  rw [hk] at hp hj
  rcases mem_insert.mp hj with h | h
  · rwa [h]
  · have hm : radial c k = -radial c i := by
      rw [radial,radial,H.sphere.antipodal H.sep hn hp,smul_neg]
    rw [mem_singleton.mp h,hm,inner_neg_right,inner_neg_right,he]

theorem remaining (h : criticalParts (N Z) = {A,B,C}) (hx : x ∈ O)
    {i : Z} (ha : i ∉ A) (hb : i ∉ B) (hc : i ∉ C) : ⟪ray c x,radial c i⟫ = 1 := by
  apply (H.coord hx _).mp
  apply H.rest x hx i
  intro hi
  rw [h,mem_insert,mem_insert,mem_singleton] at hi
  have hm := self_mem_piece (N Z) i
  rcases hi with hi|hi|hi
  · exact ha (hi ▸ hm)
  · exact hb (hi ▸ hm)
  · exact hc (hi ▸ hm)

end SectionData
#print axioms SectionData.axis_at
#print axioms SectionData.sign
end ContactProofs.PaperA
