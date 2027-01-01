/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.SectionData
import ContactProofs.PaperA.ExactMisses
import ContactProofs.PaperA.SectionCaps
import ContactProofs.PaperA.Survivors
import ContactProofs.PaperA.Budget

/-! # The four critical components at the interior endpoint -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

open scoped RealInnerProductSpace
structure QuadData {d : ℕ} (Z O : Finset (E d)) (c : E d) : Prop where
  dim : d = 6 ∨ d = 7
  sphere : OnSphere Z c
  sep : Separated Z
  size : Z.card = d + 4
  edges : noncontacts Z = 5
  count : (criticalParts (N Z)).card = 4
  outside : O.card = d - 1
  touch : ∀ x ∈ O, ∀ y ∈ O, x ≠ y → dist x y = 1
  pos : ∀ x ∈ O, 0 < excess c x
  one : ∀ x ∈ O, ∀ C ∈ criticalParts (N Z), ∃! i : Z, i ∈ C ∧ dist x i.val ≠ 1
  rest : ∀ x ∈ O, ∀ i : Z, piece (N Z) i ∉ criticalParts (N Z) → dist x i.val = 1

variable {d : ℕ} {Z O : Finset (E d)} {c x y : E d} {A B C : Finset Z}


namespace QuadData
variable (H : QuadData Z O c)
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


theorem remaining {D : Finset Z} (h : criticalParts (N Z) = {A,B,C,D}) (hx : x ∈ O)
    {i : Z} (ha : i ∉ A) (hb : i ∉ B) (hc : i ∉ C) (hd : i ∉ D) :
    ⟪ray c x,radial c i⟫ = 1 := by
  apply (H.coord hx _).mp
  apply H.rest x hx i
  intro hi
  rw [h,mem_insert,mem_insert,mem_insert,mem_singleton] at hi
  have hm := self_mem_piece (N Z) i
  rcases hi with hi|hi|hi|hi
  · exact ha (hi ▸ hm)
  · exact hb (hi ▸ hm)
  · exact hc (hi ▸ hm)
  · exact hd (hi ▸ hm)

end QuadData

/-- Spending the one extra noncontact within the section forces
all exterior points to touch and all their misses to be minimal. -/
theorem quad_data {X : Finset (E d)} (hd : d = 6 ∨ d = 7)
    (hn : X.card = 2*d+3) (hX : Separated X) (he : noncontacts X ≤ 4*d+1)
    (hz : (sphereSlice X c).card = d+4)
    (hq : (criticalParts (N (sphereSlice X c))).card = 4)
    (hi : noncontacts (sphereSlice X c) = 5) :
    QuadData (sphereSlice X c) (X \ sphereSlice X c) c := by
  let Z := sphereSlice X c
  change Z.card = d+4 at hz
  change (criticalParts (N Z)).card = 4 at hq
  change noncontacts Z = 5 at hi
  have hs : Z ⊆ X := slice_subset X c
  have hc : OnSphere Z c := slice_sphere X c
  have hZ := separated_subset hX hs
  have hoff (x : E d) (hx : x ∈ X \ Z) : dist x c ^ 2 ≠ 1/2 :=
    fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
  have hm (x : E d) (hx : x ∈ X) (hu : x ∉ Z) : 4 ≤ misses Z x := by
    rw [← hq]
    exact hc.misses_le hZ (hoff x (mem_sdiff.mpr ⟨hx,hu⟩))
  obtain ⟨T,hT,hall,hcost,hcard⟩ := outside_survivors hs 4 hm
  have hsize := card_sdiff_of_subset hs
  have heq : T = X \ Z := eq_of_subset_of_card_le hT (by omega)
  rw [heq] at hall hcost
  have hmiss (x) (hx : x ∈ X \ Z) : misses Z x = (criticalParts (N Z)).card :=
    (hcost x hx).trans hq.symm
  refine ⟨hd,hc,hZ,hz,hi,hq,show (X \ Z).card = d-1 by omega,hall,?_,?_,?_⟩
  · intro x hx
    apply sub_pos.mpr
    refine hc.radius_gt hZ (by omega) (hoff x hx) ?_
    intro z h
    exact hX (mem_sdiff.mp hx).1 (hs h) (fun h' => (mem_sdiff.mp hx).2 (h' ▸ h))
  · exact fun x hx => (hc.exact_misses hZ (hoff x hx) (hmiss x hx)).2
  · exact fun x hx => hc.touches_rest hZ (hoff x hx) (hmiss x hx)

#print axioms quad_data

end ContactProofs.PaperA
