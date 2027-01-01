/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FourMatchings

/-! # The common height of the outsiders and their contacts with the light part -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

namespace FourData
variable {d : ℕ} {Z O : Finset (E d)} {c : E d} (H : FourData Z O c)

/-- Projection to the span of the light part. -/
def low (v : E d) : E d := ∑ i ∈ H.light, H.coord v i • radial c i

include H

theorem low_row (v : E d) {i : Z} (hi : i ∈ H.light) :
    ⟪radial c i,H.low v⟫ = ⟪radial c i,v⟫ := by
  conv_rhs => rw [H.coord_spec v]
  rw [low,inner_sum,inner_sum]
  exact sum_subset (subset_univ _) fun j _ hj => by
    rw [real_inner_smul_right,H.light_orth hi hj,mul_zero]

theorem low_term (v w : E d) : H.term H.light v w = ⟪H.low v,w⟫ := by
  rw [low,sum_inner,term]
  exact sum_congr rfl fun i _ => by rw [real_inner_smul_left]

theorem low_low (v w : E d) : ⟪H.low v,w⟫ = ⟪H.low v,H.low w⟫ := by
  rw [low,sum_inner,sum_inner]
  exact sum_congr rfl fun i hi => by
    rw [real_inner_smul_left,real_inner_smul_left,H.low_row w hi]

theorem low_ext {v w : E d} (h : ∀ i ∈ H.light, ⟪radial c i,v⟫ = ⟪radial c i,w⟫) :
    H.low v = H.low w := by
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  have hh (u : E d) : ⟪H.low u,H.low v - H.low w⟫ = 0 := by
    conv_lhs => lhs; rw [low]
    rw [sum_inner]
    refine sum_eq_zero fun i hi => ?_
    rw [real_inner_smul_left,inner_sub_right,H.low_row _ hi,H.low_row _ hi,h i hi,sub_self,mul_zero]
  rw [inner_sub_left,hh,hh,sub_self]

theorem pair_term {P : Finset (E d)} (M : Matched Z O c P) (v w : E d) :
    H.term {M.a,M.b} v w = ⟪v,radial c M.a⟫ * ⟪w,radial c M.a⟫ := by
  have hv : ⟪radial c M.a,v⟫ = H.coord v M.a - H.coord v M.b := by
    conv_lhs => rw [H.coord_spec v]
    rw [inner_sum]
    have h := sum_subset (f := fun j => ⟪radial c M.a,H.coord v j • radial c j⟫)
      (subset_univ {M.a,M.b}) (fun j _ hj => by
        rw [real_inner_smul_right,
          H.sphere.radial_orth H.sep (mem_filter.mp M.mem).1 (by simp) hj,mul_zero])
    rw [← h,sum_pair M.ne,real_inner_smul_right,real_inner_smul_right,M.neg,inner_neg_right,
      H.sphere.radial_unit]
    ring
  rw [term,sum_pair M.ne,M.neg,inner_neg_left,real_inner_comm (radial c M.a) v,hv,
    real_inner_comm (radial c M.a) w]
  ring

theorem expansion {x y z w : E d} {L : Matched Z O c {x,y}} {M : Matched Z O c {x,z}}
    {R : Matched Z O c {x,w}} (hc : criticalParts (N Z) = {{L.a,L.b},{M.a,M.b},{R.a,R.b}})
    (h1 : ({L.a,L.b} : Finset Z) ≠ {M.a,M.b}) (h2 : ({L.a,L.b} : Finset Z) ≠ {R.a,R.b})
    (h3 : ({M.a,M.b} : Finset Z) ≠ {R.a,R.b}) (v u : E d) :
    ⟪v,u⟫ = ⟪v,radial c L.a⟫ * ⟪u,radial c L.a⟫ + ⟪v,radial c M.a⟫ * ⟪u,radial c M.a⟫ +
      ⟪v,radial c R.a⟫ * ⟪u,radial c R.a⟫ + ⟪H.low v,H.low u⟫ := by
  rw [H.split v u,hc,sum_insert (by simp [h1,h2]),sum_pair h3,H.pair_term L,H.pair_term M,
    H.pair_term R,H.low_term,H.low_low]
  ring

theorem light_card (h2 : ∀ C ∈ criticalParts (N Z), C.card = 2) :
    (H.light \ H.anchors).card ≤ 2 := by
  have hu : (criticalParts (N Z)).biUnion (fun C => C) ∪ H.light = univ := by
    ext i
    simp only [mem_union,mem_biUnion,mem_univ,iff_true]
    by_cases h : piece (N Z) i ∈ criticalParts (N Z)
    · exact Or.inl ⟨_,h,self_mem_piece _ _⟩
    · exact Or.inr (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hd : Disjoint ((criticalParts (N Z)).biUnion (fun C => C)) H.light := by
    refine disjoint_left.mpr fun i hi hj => ?_
    obtain ⟨C,hC,hiC⟩ := mem_biUnion.mp hi
    apply (mem_filter.mp hj).2
    rw [piece_eq (mem_filter.mp hC).1 hiC]
    exact hC
  have h := card_union_of_disjoint hd
  rw [hu,card_univ,Fintype.card_coe,card_biUnion (fun A ha B hb hn => crit_disjoint ha hb hn),
    sum_congr rfl h2,sum_const,H.count] at h
  have ha : H.anchors ⊆ H.light := fun i hi => mem_filter.mpr ⟨mem_univ _,H.anchor_light i hi⟩
  rw [card_sdiff_of_subset ha]
  have := H.spare
  simp only [smul_eq_mul] at h
  omega

/-- At least two outsiders touch the whole light part. -/
theorem free_two (h2 : ∀ C ∈ criticalParts (N Z), C.card = 2) :
    ∃ p ∈ O, ∃ q ∈ O, p ≠ q ∧ (∀ i ∈ H.light, ⟪ray c p,radial c i⟫ = 1) ∧
      ∀ i ∈ H.light, ⟪ray c q,radial c i⟫ = 1 := by
  let P := O.filter fun x => ∀ i ∈ H.light, ⟪ray c x,radial c i⟫ = 1
  let Q := O.filter fun x => ¬ ∀ i ∈ H.light, ⟪ray c x,radial c i⟫ = 1
  have hQ : Q.card ≤ (H.light \ H.anchors).card := by
    refine card_le_card_of_surjOn H.foot ?_
    intro x hx
    obtain ⟨hxO,h⟩ := mem_filter.mp hx
    push Not at h
    obtain ⟨i,hi,hne⟩ := h
    have hd : dist x i.val ≠ 1 := fun h => hne ((H.coordinate hxO i).mp h)
    exact ⟨i,mem_coe.mpr (mem_sdiff.mpr ⟨hi,fun h => hd (H.anchor_touch x hxO i h)⟩),
      H.foot_out x hxO i (mem_filter.mp hi).2 hd⟩
  have hs : P.card + Q.card = 4 := by
    rw [← H.four]
    exact card_filter_add_card_filter_not _
  have := H.light_card h2
  obtain ⟨p,hp,q,hq,hn⟩ := one_lt_card.mp (show 1 < P.card by omega)
  exact ⟨p,(mem_filter.mp hp).1,q,(mem_filter.mp hq).1,hn,(mem_filter.mp hp).2,(mem_filter.mp hq).2⟩

/-- A vector with nonpositive coordinates against the light part is a
nonpositive combination of it, so it has nonpositive product with any
vector of coordinates one. -/
theorem low_sign {p v : E d} (hp : ∀ i ∈ H.light, ⟪radial c i,p⟫ = 1)
    (hv : ∀ i ∈ H.light, ⟪radial c i,v⟫ ≤ 0) : ⟪H.low v,p⟫ ≤ 0 := by
  let w := H.coord v
  let s := ∑ i ∈ H.light, max (w i) 0 • radial c i
  have hs : ⟪s,H.low v⟫ ≤ 0 := by
    rw [show ⟪s,H.low v⟫ = ∑ i ∈ H.light, max (w i) 0 * ⟪radial c i,v⟫ by
      rw [sum_inner]
      exact sum_congr rfl fun i hi => by rw [real_inner_smul_left,H.low_row v hi]]
    refine Finset.sum_nonpos fun i hi => ?_
    exact mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _) (hv i hi)
  have hh (q : Z → ℝ) : ⟪s,∑ j ∈ H.light, q j • radial c j⟫ =
      ∑ i ∈ H.light, ∑ j ∈ H.light, max (w i) 0 * (q j * ⟪radial c i,radial c j⟫) := by
    rw [sum_inner]
    refine sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    exact sum_congr rfl fun j _ => by rw [real_inner_smul_left,real_inner_smul_right]
  have hle : ⟪s,s⟫ ≤ ⟪s,H.low v⟫ := by
    rw [show ⟪s,s⟫ = _ from hh fun i => max (w i) 0,show ⟪s,H.low v⟫ = _ from hh w]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases hij : i = j
    · subst j
      rw [H.sphere.radial_unit]
      rcases le_total (w i) 0 with h|h
      · rw [max_eq_right h]; simp
      · rw [max_eq_left h]
    · refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
      have hr : ⟪radial c i,radial c j⟫ ≤ 0 := by
        rw [H.sphere.radial_inner]
        have := H.sep i.property j.property (fun h => hij (Subtype.ext h))
        nlinarith
      exact mul_le_mul_of_nonpos_right (le_max_left _ _) hr
  have hs0 : s = 0 := (inner_self_eq_zero (𝕜 := ℝ)).mp
    (le_antisymm (hle.trans hs) real_inner_self_nonneg)
  have hsum : ∑ i ∈ H.light, max (w i) 0 = 0 := by
    have h := congrArg (fun t => ⟪t,p⟫) hs0
    simp only [s,sum_inner,real_inner_smul_left,inner_zero_left] at h
    refine Eq.trans (sum_congr rfl fun i hi => ?_) h
    rw [hp i hi,mul_one]
  rw [low,sum_inner]
  have : ∑ i ∈ H.light, ⟪H.coord v i • radial c i,p⟫ ≤ ∑ i ∈ H.light, max (w i) 0 :=
    Finset.sum_le_sum fun i hi => by
      rw [real_inner_smul_left,hp i hi,mul_one]; exact le_max_left _ _
  linarith

/-- All four outsiders have height one half and touch the light part. -/
theorem heights {x y z w : E d} (hO : O = {x,y,z,w})
    (g1 : x ≠ y) (g2 : x ≠ z) (g3 : x ≠ w) (g4 : y ≠ z) (g5 : y ≠ w) (g6 : z ≠ w)
    {L : Matched Z O c {x,y}} {M : Matched Z O c {x,z}}
    {R : Matched Z O c {x,w}} (hc : criticalParts (N Z) = {{L.a,L.b},{M.a,M.b},{R.a,R.b}})
    (h1 : ({L.a,L.b} : Finset Z) ≠ {M.a,M.b}) (h2 : ({L.a,L.b} : Finset Z) ≠ {R.a,R.b})
    (h3 : ({M.a,M.b} : Finset Z) ≠ {R.a,R.b}) :
    ∀ v ∈ O, (excess c v)⁻¹ = 2 ∧ ∀ i ∈ H.light, dist v i.val = 1 := by
  have hx : x ∈ O := by simp [hO]
  have hy : y ∈ O := by simp [hO]
  have hz : z ∈ O := by simp [hO]
  have hw : w ∈ O := by simp [hO]
  have diag (v) (hv : v ∈ O) : ⟪ray c v,ray c v⟫ =
      3 + ⟪H.low (ray c v),H.low (ray c v)⟫ := by
    rw [H.expansion hc h1 h2 h3,L.sign v hv,M.sign v hv,R.sign v hv]
    split_ifs <;> ring
  have off (v) (hv : v ∈ O) (u) (hu : u ∈ O) (hn : v ≠ u) : ⟪ray c v,ray c u⟫ =
      -1 + ⟪H.low (ray c v),H.low (ray c u)⟫ := by
    rw [H.expansion hc h1 h2 h3,L.sign v hv,M.sign v hv,R.sign v hv,L.sign u hu,M.sign u hu,
      R.sign u hu]
    rw [hO] at hv hu
    simp only [mem_insert,mem_singleton] at hv hu ⊢
    rcases hv with rfl|rfl|rfl|rfl <;> rcases hu with rfl|rfl|rfl|rfl <;>
      first
      | exact (hn rfl).elim
      | (simp [g1,g2,g3,g4,g5,g6,g1.symm,g2.symm,g3.symm,g4.symm,g5.symm,g6.symm])
  have htwo : ∀ C ∈ criticalParts (N Z), C.card = 2 := by
    intro C hC
    rw [hc] at hC
    simp only [mem_insert,mem_singleton] at hC
    rcases hC with rfl|rfl|rfl
    · exact card_pair L.ne
    · exact card_pair M.ne
    · exact card_pair R.ne
  obtain ⟨p,hp,q,hq,hpq,hpl,hql⟩ := H.free_two htwo
  have hlow : H.low (ray c p) = H.low (ray c q) := H.low_ext fun i hi => by
    rw [real_inner_comm,hpl i hi,real_inner_comm,hql i hi]
  have e1 := diag p hp
  have e2 := diag q hq
  have e3 := off p hp q hq hpq
  rw [H.ray_norm hp] at e1
  rw [H.ray_norm hq] at e2
  rw [H.ray_dot hp hq hpq,← hlow] at e3
  rw [← hlow] at e2
  have ip : 0 < (excess c p)⁻¹ := inv_pos.mpr (H.pos p hp)
  have iq : 0 < (excess c q)⁻¹ := inv_pos.mpr (H.pos q hq)
  set s := (excess c p)⁻¹ with hs
  set t := (excess c q)⁻¹ with ht
  have hst : s = t := by
    have : (s-t)*(s+t+2) = 0 := by linear_combination e1 - e2
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (by positivity))
  rw [← hst] at e3
  have hs2 : s = 2 := by
    have : (s-2)*(s+2) = 0 := by linear_combination e1 - e3
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (by positivity))
  rw [hs2] at e1 e3
  have hrho : ⟪H.low (ray c p),H.low (ray c p)⟫ = 5 := by linarith
  intro v hv
  by_cases hvp : v = p
  · subst v
    exact ⟨hs2,fun i hi => (H.coordinate hp i).mpr (hpl i hi)⟩
  have e4 := diag v hv
  have e5 := off v hv p hp hvp
  rw [H.ray_norm hv] at e4
  rw [H.ray_dot hv hp hvp,← hs,hs2] at e5
  have iv : 0 < (excess c v)⁻¹ := inv_pos.mpr (H.pos v hv)
  set m := (excess c v)⁻¹ with hm
  have hlin : H.low (ray c v - ray c p) = H.low (ray c v) - H.low (ray c p) := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    have hh (u : E d) : ⟪H.low u,H.low (ray c v - ray c p) -
        (H.low (ray c v) - H.low (ray c p))⟫ = 0 := by
      conv_lhs => lhs; rw [low]
      rw [sum_inner]
      refine sum_eq_zero fun i hi => ?_
      rw [real_inner_smul_left,inner_sub_right,inner_sub_right,H.low_row _ hi,H.low_row _ hi,
        H.low_row _ hi,inner_sub_right,sub_self,mul_zero]
    rw [inner_sub_left,inner_sub_left,hh,hh,hh]
    norm_num
  have hsign := H.low_sign (p := ray c p) (v := ray c v - ray c p)
    (fun i hi => by rw [real_inner_comm]; exact hpl i hi)
    (fun i hi => by
      rw [inner_sub_right,real_inner_comm,real_inner_comm (ray c p),hpl i hi]
      linarith [H.coordinate_le hv i])
  rw [H.low_low,hlin,inner_sub_left,hrho] at hsign
  have hnorm : ⟪H.low (ray c v) - H.low (ray c p),H.low (ray c v) - H.low (ray c p)⟫ =
      m^2 - 4 := by
    rw [inner_sub_left,inner_sub_right,inner_sub_right,hrho,
      real_inner_comm (H.low (ray c v)) (H.low (ray c p))]
    linarith
  have hnn : 0 ≤ m^2-4 := by rw [← hnorm]; exact real_inner_self_nonneg
  have hm2 : m = 2 := by nlinarith
  refine ⟨hm2,fun i hi => ?_⟩
  rw [hm2] at hnorm
  have hz : H.low (ray c v) - H.low (ray c p) = 0 :=
    (inner_self_eq_zero (𝕜 := ℝ)).mp (by rw [hnorm]; norm_num)
  apply (H.coordinate hv i).mpr
  rw [real_inner_comm,← H.low_row _ hi,sub_eq_zero.mp hz,H.low_row _ hi,real_inner_comm]
  exact hpl i hi

end FourData
#print axioms FourData.heights

end ContactProofs.PaperA
