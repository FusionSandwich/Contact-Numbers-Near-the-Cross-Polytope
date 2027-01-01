/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.PathEdges
import ContactProofs.PaperA.PathMiddle

/-! # The two pairs, path and remaining singletons -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

structure PathFrame {d : ℕ} (Z : Finset (E d)) (c : E d) where
  A : Finset Z
  B : Finset Z
  C : Finset Z
  i : Z
  j : Z
  p : Z
  q : Z
  k : Z
  a : PairAxis A i
  b : PairAxis B j
  crit : C ∈ criticalParts (N Z)
  ab : A ≠ B
  ac : A ≠ C
  bc : B ≠ C
  parts : criticalParts (N Z) = {A,B,C}
  triple : C = {p,q,k}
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
  singletons : AllTouch (partPoints (remainderPoints A B C))

namespace PathFrame
variable {d : ℕ} {Z O : Finset (E d)} {c x y : E d}

theorem make (H : SectionData Z O c) {C : Finset Z}
    (hc : C ∈ criticalParts (N Z)) (hn : C.card = 3)
    (hp : ∀ D ∈ criticalParts (N Z), D ≠ C → D.card = 2) :
    Nonempty (PathFrame Z c) := by
  have hsize : ((criticalParts (N Z)).erase C).card = 2 := by
    rw [card_erase_of_mem hc,H.count]
  obtain ⟨A,B,hab,he⟩ := card_eq_two.mp hsize
  have ha : A ∈ (criticalParts (N Z)).erase C := by simp [he]
  have hb : B ∈ (criticalParts (N Z)).erase C := by simp [he]
  obtain ⟨hac,hA⟩ := mem_erase.mp ha
  obtain ⟨hbc,hB⟩ := mem_erase.mp hb
  have hABC : criticalParts (N Z) = {A,B,C} := by
    have h := insert_erase hc
    rw [he] at h
    rw [← h]
    ext i
    simp only [mem_insert,mem_singleton]
    tauto
  have hdim := H.dim
  have ho := H.outside
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < O.card by omega)
  obtain ⟨i,hi,_⟩ := H.axis_at hx hA (hp _ hA hac)
  obtain ⟨j,hj,_⟩ := H.axis_at hx hB (hp _ hB hbc)
  obtain ⟨⟨p,hp',q,hq,hpq,ht⟩,hs⟩ := path_edges H hi hj hc hab hac hbc hn
  obtain ⟨k,hpk,hqk,hk⟩ := triple_middle hn hp' hq hpq
  have hort : ⟪radial c p,radial c q⟫ = 0 := by rw [H.sphere.radial_inner,ht,one_pow,sub_self]
  have hmem : ({p,q,k} : Finset Z) ∈ criticalParts (N Z) := by rwa [← hk]
  obtain ⟨u,v,hu,hv,huv,hmid⟩ := H.sphere.middle H.sep hmem hpq hpk hqk hort
  exact ⟨⟨A,B,C,i,j,p,q,k,hi,hj,hc,hab,hac,hbc,hABC,hk,hpq,hpk,hqk,hort,
    u,v,hu,hv,huv,hmid,hs⟩⟩

variable (F : PathFrame Z c)

abbrev rest := remainderPoints F.A F.B F.C
def singles := ∑ i ∈ F.rest, radial c i

theorem pm : F.p ∈ F.C := by simp [F.triple]
theorem qm : F.q ∈ F.C := by simp [F.triple]
theorem km : F.k ∈ F.C := by simp [F.triple]

variable (H : SectionData Z O c)
include H

theorem rest_card : (F.rest.card : ℝ) = (d : ℝ) - 4 := by
  have hdim := H.dim
  have ht : F.C.card = 3 := card_eq_three.mpr ⟨_,_,_,F.pq,F.pk,F.qk,F.triple⟩
  have hn : F.rest.card + 4 = d := by
    rw [rest,remainder_card F.a F.b F.crit F.ab F.ac F.bc,H.size,ht]
    omega
  exact eq_sub_of_add_eq (by exact_mod_cast hn)

theorem singles_orth {D : Finset Z} (hd : D ∈ criticalParts (N Z)) {j : Z} (hj : j ∈ D) :
    ⟪F.singles,radial c j⟫ = 0 := by
  rw [singles,sum_inner]
  exact sum_eq_zero fun i hi => (real_inner_comm _ _).trans
    (remainder_orth H.sphere H.sep F.parts hi hd hj)

theorem singles_one {i : Z} (hi : i ∈ F.rest) : ⟪F.singles,radial c i⟫ = 1 := by
  rw [singles,sum_inner,sum_eq_single_of_mem i hi]
  · exact H.sphere.radial_unit i
  intro j hj hne
  have he := F.singletons _ ((mem_partPoints j).mpr hj) _ ((mem_partPoints i).mpr hi)
    (Subtype.val_injective.ne hne)
  rw [H.sphere.radial_inner,he,one_pow,sub_self]

theorem singles_dot (hx : x ∈ O) : ⟪F.singles,ray c x⟫ = (d : ℝ) - 4 := by
  rw [singles,sum_inner,← F.rest_card H]
  calc
    _ = ∑ _i ∈ F.rest, (1 : ℝ) := by
      apply sum_congr rfl
      intro i hi
      obtain ⟨ha,hb,hc⟩ := remainder_mem.mp hi
      exact (real_inner_comm _ _).trans (H.remaining F.parts hx ha hb hc)
    _ = _ := by simp

end PathFrame
#print axioms PathFrame.make
#print axioms PathFrame.singles_dot
end ContactProofs.PaperA
