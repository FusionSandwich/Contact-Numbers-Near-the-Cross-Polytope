/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FourData

/-! # The four-point inequality on each critical component -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

/-- The bound for a crossing product and its equality case. -/
def Crossing (t : ℝ) (n : ℕ) : Prop := 4 ≤ t ∧ (2 < n → 4 < t) ∧ (n = 2 → t = 4)

namespace FourData
variable {d : ℕ} {Z O : Finset (E d)} {c : E d} (H : FourData Z O c)
include H

theorem make_cut {C A B : Finset Z} {a b : Z} (hC : C ∈ criticalParts (N Z))
    (ha : a ∈ A) (hb : b ∈ B) (hd : Disjoint A B) (hU : A ∪ B = C)
    (hc : ∀ i ∈ A, ∀ j ∈ B, dist i.val j.val ≠ 1 → i = a ∧ j = b) :
    ∃ u : Z → ℝ, Cut (radial c) u A B a b := by
  subst hU
  obtain ⟨u,hp,hz,h1,hk⟩ := H.relation hC
  refine ⟨u,hd,ha,hb,fun i _ => H.sphere.radial_unit i,?_,hp,hz,h1,hk,?_⟩
  · intro i _ j _ hn
    rw [H.sphere.radial_inner]
    have := H.sep i.property j.property (fun h => hn (Subtype.ext h))
    nlinarith
  · intro i hi j hj h
    refine hc i hi j hj fun hh => h ?_
    rw [H.sphere.radial_inner,hh]
    norm_num

theorem term_inner {C : Finset Z} (hC : C ∈ criticalParts (N Z)) {u : Z → ℝ}
    (hp : ∀ i ∈ C, 0 < u i) (v : E d) :
    ∃ (g : Z → ℝ) (y : E d), y = ∑ i ∈ C, (g i * u i) • radial c i ∧
      (∀ i ∈ C, ⟪radial c i,y⟫ = ⟪radial c i,v⟫) ∧ ∀ w, H.term C v w = ⟪y,w⟫ := by
  refine ⟨fun i => H.coord v i / u i,_,rfl,?_,?_⟩
  · intro i hi
    conv_rhs => rw [H.coord_spec v]
    rw [inner_sum,inner_sum]
    have h := sum_subset (f := fun j => ⟪radial c i,H.coord v j • radial c j⟫) (subset_univ C)
      (fun j _ hj => by
        rw [real_inner_smul_right,H.sphere.radial_orth H.sep (mem_filter.mp hC).1 hi hj,mul_zero])
    rw [← h]
    exact sum_congr rfl fun j hj => by rw [div_mul_cancel₀ _ (hp j hj).ne']
  · intro w
    rw [sum_inner,term]
    exact sum_congr rfl fun j hj => by
      rw [real_inner_smul_left,div_mul_cancel₀ _ (hp j hj).ne']

theorem isDiff {C : Finset Z} (hC : C ∈ criticalParts (N Z)) {u : Z → ℝ}
    (hz : ∑ i ∈ C, u i • radial c i = 0) (h1 : ∑ i ∈ C, u i = 1) {x y : E d} (hx : x ∈ O)
    (hy : y ∈ O) {m k : Z} (hm : m ∈ C) (hk : k ∈ C) (hd : dist x m.val ≠ 1)
    (hd' : dist y k.val ≠ 1) : IsDiff (radial c) u C (ray c x - ray c y) m k := by
  intro i hi
  rw [inner_sub_right,mul_sub,H.attach hC hz h1 hx hm hd i hi,H.attach hC hz h1 hy hk hd' i hi]
  ring

/-- The two products associated to a cut. -/
theorem cut_terms {C A B : Finset Z} {a b : Z} (hC : C ∈ criticalParts (N Z))
    (ha : a ∈ A) (hb : b ∈ B) (hd : Disjoint A B) (hU : A ∪ B = C)
    (hc : ∀ i ∈ A, ∀ j ∈ B, dist i.val j.val ≠ 1 → i = a ∧ j = b)
    {x y z w : E d} (hx : x ∈ O) (hy : y ∈ O) (hz : z ∈ O) (hw : w ∈ O)
    {mx my mz mw : Z} (hmx : mx ∈ A) (hdx : dist x mx.val ≠ 1) (hdy : dist y my.val ≠ 1)
    (hdz : dist z mz.val ≠ 1) (hmw : mw ∈ B) (hdw : dist w mw.val ≠ 1) :
    (my ∈ A → mz ∈ B → H.term C (ray c x - ray c y) (ray c z - ray c w) = 0) ∧
    (my ∈ B → mz ∈ A → Crossing (H.term C (ray c x - ray c y) (ray c z - ray c w)) C.card) := by
  obtain ⟨u,hcut⟩ := H.make_cut hC ha hb hd hU hc
  subst hU
  have hA : A ⊆ A ∪ B := subset_union_left
  have hB : B ⊆ A ∪ B := subset_union_right
  obtain ⟨g,v,hv,hvr,hvt⟩ := H.term_inner hC hcut.pos (ray c x - ray c y)
  have hdiff (h : my ∈ A ∪ B) : IsDiff (radial c) u (A ∪ B) v mx my := by
    intro i hi
    rw [hvr i hi]
    exact H.isDiff hC hcut.zero hcut.one hx hy (hA hmx) h hdx hdy i hi
  constructor
  · intro h1 h2
    rw [hvt]
    exact hcut.same_side hv (hdiff (hA h1))
      (H.isDiff hC hcut.zero hcut.one hz hw (hB h2) (hB hmw) hdz hdw) hmx h1 h2 hmw
  · intro h1 h2
    rw [hvt]
    have hh := H.isDiff hC hcut.zero hcut.one hz hw (hA h2) (hB hmw) hdz hdw
    obtain ⟨h3,h4⟩ := hcut.other_side hv (hdiff (hB h1)) hh hmx h1 h2 hmw
    exact ⟨h3,h4,hcut.pair_side hv (hdiff (hB h1)) hh hmx h1 h2 hmw⟩

/-- Each component divides the outsiders into two pairs. -/
theorem sides {C : Finset Z} (hC : C ∈ criticalParts (N Z)) {x : E d} (hx : x ∈ O) :
    ∃ A ⊆ C, A.Nonempty ∧ (C \ A).Nonempty ∧ ∃ P ⊆ O,
      P = O.filter (fun x => ∃ i ∈ A, dist x i.val ≠ 1) ∧ P.card = 2 ∧ x ∈ P ∧
      (∀ y ∈ P, ∀ z ∈ O, z ∉ P → ∀ w ∈ O, w ∉ P →
        H.term C (ray c x - ray c y) (ray c z - ray c w) = 0) ∧
      ∀ y ∈ O, y ∉ P → ∀ z ∈ P, ∀ w ∈ O, w ∉ P →
        Crossing (H.term C (ray c x - ray c y) (ray c z - ray c w)) C.card := by
  have main (A B : Finset Z) (a : Z) (ha : a ∈ A) (b : Z) (hb : b ∈ B) (hd : Disjoint A B)
      (hU : A ∪ B = C) (hc : ∀ i ∈ A, ∀ j ∈ B, dist i.val j.val ≠ 1 → i = a ∧ j = b)
      (hn : (O.filter fun x => ∃ i ∈ A, dist x i.val ≠ 1).card = 2)
      (hxA : ∃ i ∈ A, dist x i.val ≠ 1) :
      ∃ A ⊆ C, A.Nonempty ∧ (C \ A).Nonempty ∧ ∃ P ⊆ O,
      P = O.filter (fun x => ∃ i ∈ A, dist x i.val ≠ 1) ∧ P.card = 2 ∧ x ∈ P ∧
      (∀ y ∈ P, ∀ z ∈ O, z ∉ P → ∀ w ∈ O, w ∉ P →
        H.term C (ray c x - ray c y) (ray c z - ray c w) = 0) ∧
      ∀ y ∈ O, y ∉ P → ∀ z ∈ P, ∀ w ∈ O, w ∉ P →
        Crossing (H.term C (ray c x - ray c y) (ray c z - ray c w)) C.card := by
    have hB (y) (hy : y ∈ O) (hyn : y ∉ O.filter fun x => ∃ i ∈ A, dist x i.val ≠ 1) :
        ∃ i ∈ B, dist y i.val ≠ 1 := by
      obtain ⟨i,⟨hi,h⟩,_⟩ := H.one y hy C hC
      rw [← hU,mem_union] at hi
      rcases hi with hi|hi
      · exact (hyn (mem_filter.mpr ⟨hy,i,hi,h⟩)).elim
      · exact ⟨i,hi,h⟩
    obtain ⟨mx,hmx,hdx⟩ := hxA
    refine ⟨A,by rw [← hU]; exact subset_union_left,⟨a,ha⟩,⟨b,mem_sdiff.mpr
      ⟨by rw [← hU]; exact mem_union_right _ hb,fun h => disjoint_left.mp hd h hb⟩⟩,
      _,filter_subset _ _,rfl,hn,mem_filter.mpr ⟨hx,mx,hmx,hdx⟩,?_,?_⟩
    · intro y hy z hz hzP w hw hwP
      obtain ⟨hyO,my,hmy,hdy⟩ := mem_filter.mp hy
      obtain ⟨mz,hmz,hdz⟩ := hB z hz hzP
      obtain ⟨mw,hmw,hdw⟩ := hB w hw hwP
      exact (H.cut_terms hC ha hb hd hU hc hx hyO hz hw hmx hdx hdy hdz hmw hdw).1 hmy hmz
    · intro y hy hyP z hz w hw hwP
      obtain ⟨hzO,mz,hmz,hdz⟩ := mem_filter.mp hz
      obtain ⟨my,hmy,hdy⟩ := hB y hy hyP
      obtain ⟨mw,hmw,hdw⟩ := hB w hw hwP
      exact (H.cut_terms hC ha hb hd hU hc hx hy hzO hw hmx hdx hdy hdz hmw hdw).2 hmy hmz
  obtain ⟨A,B,a,ha,b,hb,hd,hU,hc,hn⟩ := H.cut C hC
  by_cases h : ∃ i ∈ A, dist x i.val ≠ 1
  · exact main A B a ha b hb hd hU hc hn h
  have he : O.filter (fun x => ∃ i ∈ B, dist x i.val ≠ 1) =
      O.filter (fun x => ¬ ∃ i ∈ A, dist x i.val ≠ 1) := by
    refine filter_congr fun y hy => ?_
    obtain ⟨i,⟨hi,h⟩,hu⟩ := H.one y hy C hC
    constructor
    · rintro ⟨j,hj,h'⟩ ⟨k,hk,h''⟩
      have := (hu j ⟨by rw [← hU]; exact mem_union_right _ hj,h'⟩).trans
        (hu k ⟨by rw [← hU]; exact mem_union_left _ hk,h''⟩).symm
      exact disjoint_left.mp hd hk (this ▸ hj)
    · intro hh
      rw [← hU,mem_union] at hi
      rcases hi with hi|hi
      · exact (hh ⟨i,hi,h⟩).elim
      · exact ⟨i,hi,h⟩
  refine main B A b hb a ha hd.symm (by rw [union_comm]; exact hU)
    (fun i hi j hj hh => (hc j hj i hi (by rwa [dist_comm])).symm) ?_ ?_
  · have hf := card_filter_add_card_filter_not (s := O) (fun x => ∃ i ∈ A, dist x i.val ≠ 1)
    rw [hn,H.four] at hf
    rw [he]
    omega
  · have hm : x ∈ O.filter fun x => ∃ i ∈ B, dist x i.val ≠ 1 := by
      rw [he]; exact mem_filter.mpr ⟨hx,h⟩
    exact (mem_filter.mp hm).2

theorem term_neg (C : Finset Z) (v w z : E d) :
    H.term C v (w-z) = -H.term C v (z-w) := by
  rw [term,term,← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by rw [← neg_sub z w,inner_neg_right,mul_neg]

/-- The three products of one component, with x as the reference outsider. -/
theorem trichotomy {C : Finset Z} (hC : C ∈ criticalParts (N Z)) {x y z w : E d}
    (hO : O = {x,y,z,w}) (h1 : x ≠ y) (h2 : x ≠ z) (h3 : x ≠ w) (h4 : y ≠ z) (h5 : y ≠ w)
    (h6 : z ≠ w) :
    let t1 := H.term C (ray c x - ray c y) (ray c z - ray c w)
    let t2 := H.term C (ray c x - ray c z) (ray c y - ray c w)
    let t3 := H.term C (ray c x - ray c w) (ray c y - ray c z)
    ∃ A ⊆ C, A.Nonempty ∧ (C \ A).Nonempty ∧
      let P := O.filter (fun x => ∃ i ∈ A, dist x i.val ≠ 1)
      (P = {x,y} ∧ t1 = 0 ∧ Crossing t2 C.card ∧ Crossing t3 C.card) ∨
      (P = {x,z} ∧ t2 = 0 ∧ Crossing t1 C.card ∧ Crossing (-t3) C.card) ∨
      (P = {x,w} ∧ t3 = 0 ∧ Crossing (-t1) C.card ∧ Crossing (-t2) C.card) := by
  have hx : x ∈ O := by simp [hO]
  have hy : y ∈ O := by simp [hO]
  have hz : z ∈ O := by simp [hO]
  have hw : w ∈ O := by simp [hO]
  obtain ⟨A,hA,hAn,hBn,P,hP,he,hcard,hxP,hs,hc⟩ := H.sides hC hx
  refine ⟨A,hA,hAn,hBn,?_⟩
  rw [← he]
  have hmem : ∃ v ∈ O, v ≠ x ∧ P = {x,v} := by
    obtain ⟨p,q,hpq,hh⟩ := card_eq_two.mp hcard
    have hp : p ∈ O := hP (by simp [hh])
    have hq : q ∈ O := hP (by simp [hh])
    rw [hh,mem_insert,mem_singleton] at hxP
    rcases hxP with rfl|rfl
    · exact ⟨q,hq,hpq.symm,hh⟩
    · exact ⟨p,hp,hpq,by rw [hh,pair_comm]⟩
  obtain ⟨v,hv,hvx,hPv⟩ := hmem
  rw [hO,mem_insert,mem_insert,mem_insert,mem_singleton] at hv
  have hin (t) : t ∈ P ↔ t = x ∨ t = v := by rw [hPv]; simp
  rcases hv with hv|hv|hv|hv
  · exact (hvx hv).elim
  · subst v
    refine Or.inl ⟨hPv,hs y ?_ z hz ?_ w hw ?_,hc z hz ?_ y ?_ w hw ?_,hc w hw ?_ y ?_ z hz ?_⟩ <;>
      rw [hin] <;> simp [h1,h2,h3,h4,h5,h6,h1.symm,h2.symm,h3.symm,h4.symm,h5.symm,h6.symm]
  · subst v
    refine Or.inr (Or.inl ⟨hPv,hs z ?_ y hy ?_ w hw ?_,hc y hy ?_ z ?_ w hw ?_,?_⟩)
    case inr.inl.refine_7 =>
      rw [← H.term_neg]
      refine hc w hw ?_ z ?_ y hy ?_ <;>
      rw [hin] <;> simp [h1,h2,h3,h4,h5,h6,h1.symm,h2.symm,h3.symm,h4.symm,h5.symm,h6.symm]
    all_goals
      rw [hin]; simp [h1,h2,h3,h4,h5,h6,h1.symm,h2.symm,h3.symm,h4.symm,h5.symm,h6.symm]
  · subst v
    refine Or.inr (Or.inr ⟨hPv,hs w ?_ y hy ?_ z hz ?_,?_,?_⟩)
    case inr.inr.refine_4 =>
      rw [← H.term_neg]
      refine hc y hy ?_ w ?_ z hz ?_ <;>
      rw [hin] <;> simp [h1,h2,h3,h4,h5,h6,h1.symm,h2.symm,h3.symm,h4.symm,h5.symm,h6.symm]
    case inr.inr.refine_5 =>
      rw [← H.term_neg]
      refine hc z hz ?_ w ?_ y hy ?_ <;>
      rw [hin] <;> simp [h1,h2,h3,h4,h5,h6,h1.symm,h2.symm,h3.symm,h4.symm,h5.symm,h6.symm]
    all_goals
      rw [hin]; simp [h1,h2,h3,h4,h5,h6,h1.symm,h2.symm,h3.symm,h4.symm,h5.symm,h6.symm]

end FourData
#print axioms FourData.trichotomy

end ContactProofs.PaperA
