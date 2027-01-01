/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FourSides

/-! # The three components are pairs with different matchings -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

/-- A critical pair together with the two outsiders missing its second end. -/
structure Matched {d : ℕ} (Z O : Finset (E d)) (c : E d) (P : Finset (E d)) where
  a : Z
  b : Z
  ne : a ≠ b
  mem : ({a,b} : Finset Z) ∈ criticalParts (N Z)
  neg : radial c b = -radial c a
  sign : ∀ v ∈ O, ⟪ray c v,radial c a⟫ = if v ∈ P then 1 else -1

namespace FourData
variable {d : ℕ} {Z O : Finset (E d)} {c : E d} (H : FourData Z O c)
include H

theorem crit_two {C : Finset Z} (hC : C ∈ criticalParts (N Z)) : 2 ≤ C.card :=
  (mem_filter.mp hC).2.two_le (N_diag Z) (critical_psd H.sep hC)

theorem anchor_sum : ∑ C ∈ criticalParts (N Z), C.card ≤ 8 := by
  rw [← card_biUnion (fun A ha B hb hn => crit_disjoint ha hb hn)]
  have hd : Disjoint ((criticalParts (N Z)).biUnion fun C => C) H.anchors := by
    refine disjoint_left.mpr fun i hi hj => ?_
    obtain ⟨C,hC,hiC⟩ := mem_biUnion.mp hi
    apply H.anchor_light i hj
    rw [piece_eq (mem_filter.mp hC).1 hiC]
    exact hC
  have h := card_le_univ (((criticalParts (N Z)).biUnion fun C => C) ∪ H.anchors)
  rw [card_union_of_disjoint hd,Fintype.card_coe] at h
  have := H.spare
  omega

theorem make_matched {C A P : Finset Z} {Q : Finset (E d)} (_ : P = P)
    (hC : C ∈ criticalParts (N Z)) (hc : C.card = 2)
    (hA : A ⊆ C) (hAn : A.Nonempty) (hBn : (C \ A).Nonempty)
    (hQ : O.filter (fun x => ∃ i ∈ A, dist x i.val ≠ 1) = Q) :
    ∃ M : Matched Z O c Q, C = {M.a,M.b} := by
  obtain ⟨b,hb⟩ := hAn
  obtain ⟨a,ha⟩ := hBn
  obtain ⟨haC,haA⟩ := mem_sdiff.mp ha
  have hne : a ≠ b := fun h => haA (h ▸ hb)
  have he : C = {a,b} := (eq_of_subset_of_card_le
    (by simp [insert_subset_iff,haC,hA hb]) (by rw [hc,card_pair hne])).symm
  have hAb (i) (hi : i ∈ A) : i = b := by
    have := hA hi
    rw [he,mem_insert,mem_singleton] at this
    exact this.resolve_left fun h => haA (h ▸ hi)
  have hn : radial c b = -radial c a := by
    rw [radial,radial,H.sphere.antipodal H.sep hne (he ▸ hC),smul_neg]
  refine ⟨⟨a,b,hne,he ▸ hC,hn,?_⟩,he⟩
  intro v hv
  rw [← hQ]
  by_cases h : dist v b.val = 1
  · rw [if_neg]
    · have := (H.coordinate hv b).mp h
      rw [hn,inner_neg_right] at this
      linarith
    · intro hh
      obtain ⟨_,i,hi,hd⟩ := mem_filter.mp hh
      rw [hAb i hi] at hd
      exact hd h
  · rw [if_pos (mem_filter.mpr ⟨hv,b,hb,h⟩)]
    apply (H.coordinate hv a).mp
    by_contra h'
    obtain ⟨k,_,hk⟩ := H.one v hv C hC
    exact hne ((hk a ⟨haC,h'⟩).trans (hk b ⟨hA hb,h⟩).symm)

/-- The sums of the products over all components vanish. -/
theorem total {x y z w : E d} (hx : x ∈ O) (hy : y ∈ O) (hz : z ∈ O) (hw : w ∈ O)
    (h1 : x ≠ z) (h2 : x ≠ w) (h3 : y ≠ z) (h4 : y ≠ w) :
    ∑ C ∈ criticalParts (N Z), H.term C (ray c x - ray c y) (ray c z - ray c w) = 0 := by
  have h := H.split (ray c x - ray c y) (ray c z - ray c w)
  rw [H.opposite hx hy hz hw h1 h2 h3 h4,H.light_term hx hy hz hw h1 h2 h3 h4,add_zero] at h
  exact h.symm

/-- Lemma `j3:petersen`: all components are pairs and the three matchings
of the outsiders occur once each. -/
theorem matchings {x y z w : E d} (hO : O = {x,y,z,w})
    (h1 : x ≠ y) (h2 : x ≠ z) (h3 : x ≠ w) (h4 : y ≠ z) (h5 : y ≠ w) (h6 : z ≠ w) :
    ∃ (L : Matched Z O c {x,y}) (M : Matched Z O c {x,z}) (R : Matched Z O c {x,w}),
      criticalParts (N Z) = {{L.a,L.b},{M.a,M.b},{R.a,R.b}} ∧
      ({L.a,L.b} : Finset Z) ≠ {M.a,M.b} ∧ ({L.a,L.b} : Finset Z) ≠ {R.a,R.b} ∧
      ({M.a,M.b} : Finset Z) ≠ {R.a,R.b} := by
  have hx : x ∈ O := by simp [hO]
  have hy : y ∈ O := by simp [hO]
  have hz : z ∈ O := by simp [hO]
  have hw : w ∈ O := by simp [hO]
  obtain ⟨A,B,C,hAB,hAC,hBC,hcrit⟩ := card_eq_three.mp H.count
  have hA : A ∈ criticalParts (N Z) := by simp [hcrit]
  have hB : B ∈ criticalParts (N Z) := by simp [hcrit]
  have hC : C ∈ criticalParts (N Z) := by simp [hcrit]
  have a2 := H.crit_two hA
  have b2 := H.crit_two hB
  have c2 := H.crit_two hC
  have hs := H.anchor_sum
  have e1 := H.total hx hy hz hw h2 h3 h4 h5
  have e2 := H.total hx hz hy hw h1 h3 h4.symm h6
  have e3 := H.total hx hw hy hz h1 h2 h5.symm h6.symm
  have hnB : A ∉ ({B,C} : Finset (Finset Z)) := by simp [hAB,hAC]
  rw [hcrit,sum_insert hnB,sum_pair hBC] at hs e1 e2 e3
  have finish (A B C : Finset Z) (hA : A ∈ criticalParts (N Z)) (hB : B ∈ criticalParts (N Z))
      (hC : C ∈ criticalParts (N Z)) (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
      (hcrit : criticalParts (N Z) = {A,B,C}) (ha : A.card = 2) (hb : B.card = 2)
      (hc : C.card = 2) (A' : Finset Z) (hA1 : A' ⊆ A) (hA2 : A'.Nonempty)
      (hA3 : (A \ A').Nonempty) (hA4 : O.filter (fun x => ∃ i ∈ A', dist x i.val ≠ 1) = {x,y})
      (B' : Finset Z) (hB1 : B' ⊆ B) (hB2 : B'.Nonempty)
      (hB3 : (B \ B').Nonempty) (hB4 : O.filter (fun x => ∃ i ∈ B', dist x i.val ≠ 1) = {x,z})
      (C' : Finset Z) (hC1 : C' ⊆ C) (hC2 : C'.Nonempty)
      (hC3 : (C \ C').Nonempty) (hC4 : O.filter (fun x => ∃ i ∈ C', dist x i.val ≠ 1) = {x,w}) :
      ∃ (L : Matched Z O c {x,y}) (M : Matched Z O c {x,z}) (R : Matched Z O c {x,w}),
      criticalParts (N Z) = {{L.a,L.b},{M.a,M.b},{R.a,R.b}} ∧
      ({L.a,L.b} : Finset Z) ≠ {M.a,M.b} ∧ ({L.a,L.b} : Finset Z) ≠ {R.a,R.b} ∧
      ({M.a,M.b} : Finset Z) ≠ {R.a,R.b} := by
    obtain ⟨L,hL⟩ := H.make_matched (P := A) rfl hA ha hA1 hA2 hA3 hA4
    obtain ⟨M,hM⟩ := H.make_matched (P := A) rfl hB hb hB1 hB2 hB3 hB4
    obtain ⟨R,hR⟩ := H.make_matched (P := A) rfl hC hc hC1 hC2 hC3 hC4
    refine ⟨L,M,R,?_,?_,?_,?_⟩
    · rw [← hL,← hM,← hR]; exact hcrit
    · rw [← hL,← hM]; exact hAB
    · rw [← hL,← hR]; exact hAC
    · rw [← hM,← hR]; exact hBC
  have p1 : ({A,B,C} : Finset (Finset Z)) = {A,C,B} := by rw [pair_comm B C]
  have p2 : ({A,B,C} : Finset (Finset Z)) = {B,A,C} := insert_comm _ _ _
  have p3 : ({A,B,C} : Finset (Finset Z)) = {B,C,A} := by rw [p2,pair_comm A C]
  have p4 : ({A,B,C} : Finset (Finset Z)) = {C,A,B} := by rw [p1]; exact insert_comm _ _ _
  have p5 : ({A,B,C} : Finset (Finset Z)) = {C,B,A} := by rw [p4,pair_comm A B]
  -- equality of the crossing products and one pair force all to be pairs
  have two {s t : ℝ} {m n : ℕ} (h : Crossing s m) (h' : Crossing t n) (he : s = t)
      (hm : 2 ≤ m) (hn : 2 ≤ n) : m = 2 ↔ n = 2 := by
    constructor
    · intro hh
      by_contra hne
      have := h.2.2 hh
      have := h'.2.1 (by omega)
      linarith
    · intro hh
      by_contra hne
      have := h'.2.2 hh
      have := h.2.1 (by omega)
      linarith
  obtain ⟨A',hA1,hA2,hA3,hA4⟩ := H.trichotomy hA hO h1 h2 h3 h4 h5 h6
  obtain ⟨B',hB1,hB2,hB3,hB4⟩ := H.trichotomy hB hO h1 h2 h3 h4 h5 h6
  obtain ⟨C',hC1,hC2,hC3,hC4⟩ := H.trichotomy hC hO h1 h2 h3 h4 h5 h6
  rcases hA4 with ⟨hA4,a0,ap,aq⟩|⟨hA4,a0,ap,aq⟩|⟨hA4,a0,ap,aq⟩ <;>
  rcases hB4 with ⟨hB4,b0,bp,bq⟩|⟨hB4,b0,bp,bq⟩|⟨hB4,b0,bp,bq⟩ <;>
  rcases hC4 with ⟨hC4,c0,cp,cq⟩|⟨hC4,c0,cp,cq⟩|⟨hC4,c0,cp,cq⟩ <;>
  first
  | (exfalso
     have := ap.1; have := aq.1; have := bp.1; have := bq.1; have := cp.1; have := cq.1
     linarith)
  | skip
  · have i1 := two bp (s := _) cp (by linarith) b2 c2
    have i2 := two ap cq (by linarith) a2 c2
    exact finish A B C hA hB hC hAB hAC hBC hcrit (by omega) (by omega) (by omega)
      A' hA1 hA2 hA3 hA4 B' hB1 hB2 hB3 hB4 C' hC1 hC2 hC3 hC4
  · have i1 := two cp bp (by linarith) c2 b2
    have i2 := two ap bq (by linarith) a2 b2
    exact finish A C B hA hC hB hAC hAB hBC.symm (hcrit.trans p1) (by omega) (by omega) (by omega)
      A' hA1 hA2 hA3 hA4 C' hC1 hC2 hC3 hC4 B' hB1 hB2 hB3 hB4
  · have i1 := two ap cp (by linarith) a2 c2
    have i2 := two bp cq (by linarith) b2 c2
    exact finish B A C hB hA hC hAB.symm hBC hAC (hcrit.trans p2) (by omega) (by omega) (by omega)
      B' hB1 hB2 hB3 hB4 A' hA1 hA2 hA3 hA4 C' hC1 hC2 hC3 hC4
  · have i1 := two ap bp (by linarith) a2 b2
    have i2 := two cp bq (by linarith) c2 b2
    exact finish C A B hC hA hB hAC.symm hBC.symm hAB (hcrit.trans p4) (by omega) (by omega)
      (by omega) C' hC1 hC2 hC3 hC4 A' hA1 hA2 hA3 hA4 B' hB1 hB2 hB3 hB4
  · have i1 := two cp ap (by linarith) c2 a2
    have i2 := two bp aq (by linarith) b2 a2
    exact finish B C A hB hC hA hBC hAB.symm hAC.symm (hcrit.trans p3) (by omega) (by omega)
      (by omega) B' hB1 hB2 hB3 hB4 C' hC1 hC2 hC3 hC4 A' hA1 hA2 hA3 hA4
  · have i1 := two bp ap (by linarith) b2 a2
    have i2 := two cp aq (by linarith) c2 a2
    exact finish C B A hC hB hA hBC.symm hAC.symm hAB.symm (hcrit.trans p5) (by omega) (by omega)
      (by omega) C' hC1 hC2 hC3 hC4 B' hB1 hB2 hB3 hB4 A' hA1 hA2 hA3 hA4

end FourData
#print axioms FourData.matchings

end ContactProofs.PaperA
