/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import Mathlib

/-! # Potentials across a one-edge cut of a critical component

A weighted family of unit vectors with nonpositive inner products and
one positive relation is viewed as a weighted graph. The two bounds here
are the four-point conditions used for the last four outsiders. -/

open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {ι V : Type*} [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A critical family, divided into two sides joined by one edge. -/
structure Cut (r : ι → V) (u : ι → ℝ) (A B : Finset ι) (a b : ι) : Prop where
  disj : Disjoint A B
  am : a ∈ A
  bm : b ∈ B
  unit : ∀ i ∈ A ∪ B, ⟪r i,r i⟫ = 1
  neg : ∀ i ∈ A ∪ B, ∀ j ∈ A ∪ B, i ≠ j → ⟪r i,r j⟫ ≤ 0
  pos : ∀ i ∈ A ∪ B, 0 < u i
  zero : ∑ i ∈ A ∪ B, u i • r i = 0
  one : ∑ i ∈ A ∪ B, u i = 1
  ker : ∀ f : ι → ℝ, ∑ i ∈ A ∪ B, f i • r i = 0 →
    ∀ i ∈ A ∪ B, ∀ j ∈ A ∪ B, f i * u j = f j * u i
  cross : ∀ i ∈ A, ∀ j ∈ B, ⟪r i,r j⟫ ≠ 0 → i = a ∧ j = b

/-- The linear data of a difference of two attachment vectors. -/
def IsDiff (r : ι → V) (u : ι → ℝ) (C : Finset ι) (y : V) (m k : ι) : Prop :=
  ∀ i ∈ C, u i * ⟪r i,y⟫ = (if i = k then 1 else 0) - (if i = m then 1 else 0)

namespace Cut
variable {r : ι → V} {u : ι → ℝ} {A B : Finset ι} {a b : ι}

theorem swap (H : Cut r u A B a b) : Cut r u B A b a where
  disj := H.disj.symm
  am := H.bm
  bm := H.am
  unit := by rw [union_comm]; exact H.unit
  neg := by rw [union_comm]; exact H.neg
  pos := by rw [union_comm]; exact H.pos
  zero := by rw [union_comm]; exact H.zero
  one := by rw [union_comm]; exact H.one
  ker := by rw [union_comm]; exact H.ker
  cross i hi j hj h := (H.cross j hj i hi (by rwa [real_inner_comm])).symm

variable (H : Cut r u A B a b)
include H

theorem shift (g : ι → ℝ) (t : ℝ) :
    ∑ i ∈ A ∪ B, (g i * u i) • r i = ∑ i ∈ A ∪ B, ((g i - t) * u i) • r i := by
  have h : ∑ i ∈ A ∪ B, ((g i - t) * u i) • r i =
      ∑ i ∈ A ∪ B, (g i * u i) • r i - t • ∑ i ∈ A ∪ B, u i • r i := by
    rw [smul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [smul_smul,← sub_smul]; ring_nf
  rw [h,H.zero,smul_zero,sub_zero]

/-- The maximum principle on the first side. -/
theorem le_end {g : ι → ℝ} {y : V} (hy : y = ∑ i ∈ A ∪ B, (g i * u i) • r i)
    (hn : ∀ i ∈ A, ⟪r i,y⟫ ≤ 0) : ∀ i ∈ A, g i ≤ g a := by
  let h := fun i => max (g i - g a) 0
  let z := ∑ i ∈ A, (h i * u i) • r i
  have hA : A ⊆ A ∪ B := subset_union_left
  have h0 (i) : 0 ≤ h i := le_max_right _ _
  have ha : h a = 0 := by simp [h]
  have hzy : ⟪z,y⟫ ≤ 0 := by
    rw [show ⟪z,y⟫ = ∑ i ∈ A, h i * u i * ⟪r i,y⟫ by
      simp only [z,sum_inner,real_inner_smul_left]]
    refine Finset.sum_nonpos fun i hi => ?_
    have h1 : 0 ≤ h i * u i := mul_nonneg (h0 i) (H.pos i (hA hi)).le
    exact mul_nonpos_of_nonneg_of_nonpos h1 (hn i hi)
  have hzz : ⟪z,z⟫ ≤ ⟪z,y⟫ := by
    have hh (T : Finset ι) (q : ι → ℝ) : ⟪z,∑ j ∈ T, (q j * u j) • r j⟫ =
        ∑ i ∈ A, ∑ j ∈ T, h i * u i * (q j * u j * ⟪r i,r j⟫) := by
      rw [sum_inner]
      refine sum_congr rfl fun i _ => ?_
      rw [inner_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [real_inner_smul_left,real_inner_smul_right]
    rw [show ⟪z,z⟫ = _ from hh A h,hy,H.shift g (g a),hh (A ∪ B)]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [sum_union H.disj]
    have hB' : ∑ j ∈ B, h i * u i * ((g j - g a) * u j * ⟪r i,r j⟫) = 0 := by
      refine sum_eq_zero fun j hj => ?_
      by_cases hij : ⟪r i,r j⟫ = 0
      · rw [hij]; ring
      · rw [(H.cross i hi j hj hij).1,ha]; ring
    have hle : ∑ j ∈ A, h i * u i * (h j * u j * ⟪r i,r j⟫) ≤
        ∑ j ∈ A, h i * u i * ((g j - g a) * u j * ⟪r i,r j⟫) := by
      refine sum_le_sum fun j hj => ?_
      have hui := (H.pos i (hA hi)).le
      have huj := (H.pos j (hA hj)).le
      by_cases hij : i = j
      · subst j
        rw [H.unit i (hA hi)]
        rcases le_total (g i - g a) 0 with ht | ht
        · have : h i = 0 := max_eq_right ht
          simp [this]
        · have : h i = g i - g a := max_eq_left ht
          rw [this]
      · have hr := H.neg i (hA hi) j (hA hj) hij
        have hh : g j - g a ≤ h j := le_max_left _ _
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (h0 i) hui)
        exact mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_right hh huj) hr
    linarith
  have hz : z = 0 := inner_self_eq_zero.mp (le_antisymm (hzz.trans hzy) real_inner_self_nonneg)
  let f := fun i => if i ∈ A then h i * u i else 0
  have hf : ∑ i ∈ A ∪ B, f i • r i = 0 := by
    rw [sum_union H.disj]
    have h1 : ∑ i ∈ A, f i • r i = z := sum_congr rfl fun i hi => by simp [f,hi]
    have h2 : ∑ i ∈ B, f i • r i = 0 := sum_eq_zero fun i hi => by
      have hn : i ∉ A := fun h => disjoint_left.mp H.disj h hi
      simp only [f,if_neg hn,zero_smul]
    rw [h1,h2,hz,add_zero]
  intro i hi
  have hb := H.ker f hf i (hA hi) b (subset_union_right H.bm)
  have hbn : b ∉ A := fun h => disjoint_left.mp H.disj h H.bm
  simp only [f,hi,hbn,if_true,if_false,zero_mul] at hb
  have hp := mul_pos (H.pos i (hA hi)) (H.pos b (subset_union_right H.bm))
  have hh : h i = 0 := by
    have : h i * (u i * u b) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right hp.ne'
  have := le_max_left (g i - g a) 0
  change g i - g a ≤ h i at this
  linarith

/-- The flow through the unique crossing edge. -/
theorem flux {g : ι → ℝ} {y : V} (hy : y = ∑ i ∈ A ∪ B, (g i * u i) • r i) :
    ∑ i ∈ A, u i * ⟪r i,y⟫ = (g b - g a) * (u a * u b * ⟪r a,r b⟫) := by
  let w := ∑ i ∈ A, u i • r i
  have hw : w = -∑ i ∈ B, u i • r i := by
    have h := H.zero
    rw [sum_union H.disj] at h
    exact eq_neg_of_add_eq_zero_left h
  have hl : ∑ i ∈ A, u i * ⟪r i,y⟫ = ⟪w,y⟫ := by
    simp only [w,sum_inner,real_inner_smul_left]
  rw [hl,hy,H.shift g (g a),inner_sum,sum_union H.disj]
  have h1 : ∑ j ∈ A, ⟪w,((g j - g a) * u j) • r j⟫ = 0 := by
    refine sum_eq_zero fun j hj => ?_
    rw [real_inner_smul_right]
    by_cases hja : j = a
    · subst j; ring
    have : ⟪w,r j⟫ = 0 := by
      rw [hw,inner_neg_left,sum_inner,sum_eq_zero,neg_zero]
      intro k hk
      rw [real_inner_smul_left]
      by_contra hne
      exact hja (H.cross j hj k hk (fun h => hne (by rw [real_inner_comm,h,mul_zero]))).1
    rw [this,mul_zero]
  have h2 : ∑ j ∈ B, ⟪w,((g j - g a) * u j) • r j⟫ =
      ⟪w,((g b - g a) * u b) • r b⟫ := by
    refine sum_eq_single_of_mem b H.bm fun j hj hjb => ?_
    rw [real_inner_smul_right]
    have : ⟪w,r j⟫ = 0 := by
      simp only [w,sum_inner,real_inner_smul_left]
      refine sum_eq_zero fun k hk => ?_
      by_contra hne
      exact hjb (H.cross k hk j hj (fun h => hne (by rw [h,mul_zero]))).2
    rw [this,mul_zero]
  have h3 : ⟪w,r b⟫ = u a * ⟪r a,r b⟫ := by
    simp only [w,sum_inner,real_inner_smul_left]
    refine sum_eq_single_of_mem a H.am fun j hj hja => ?_
    by_contra hne
    exact hja (H.cross j hj b H.bm (fun h => hne (by rw [h,mul_zero]))).1
  rw [h1,h2,real_inner_smul_right,h3]
  ring

omit H in
theorem pairing {g : ι → ℝ} {x y : V} {m k : ι} (hy : y = ∑ i ∈ A ∪ B, (g i * u i) • r i)
    (hx : IsDiff r u (A ∪ B) x m k) (hm : m ∈ A ∪ B) (hk : k ∈ A ∪ B) :
    ⟪y,x⟫ = g k - g m := by
  rw [hy,sum_inner]
  have h : ∑ i ∈ A ∪ B, ⟪(g i * u i) • r i,x⟫ =
      ∑ i ∈ A ∪ B, ((if i = k then g i else 0) - (if i = m then g i else 0)) := by
    refine sum_congr rfl fun i hi => ?_
    rw [real_inner_smul_left,mul_assoc,hx i hi,mul_sub,mul_ite,mul_ite,mul_one,mul_zero]
  rw [h,sum_sub_distrib,sum_ite_eq' _ k,sum_ite_eq' _ m,if_pos hm,if_pos hk]

/-- Attachments on the same side give orthogonal differences. -/
theorem same_side {g : ι → ℝ} {x y : V} {m k p q : ι}
    (hy : y = ∑ i ∈ A ∪ B, (g i * u i) • r i) (hd : IsDiff r u (A ∪ B) y m k)
    (hx : IsDiff r u (A ∪ B) x p q) (hm : m ∈ A) (hk : k ∈ A) (hp : p ∈ B) (hq : q ∈ B) :
    ⟪y,x⟫ = 0 := by
  have hb (i) (hi : i ∈ B) : ⟪r i,y⟫ = 0 := by
    have h := hd i (subset_union_right hi)
    rw [if_neg (fun h : i = k => disjoint_left.mp H.disj hk (h ▸ hi)),
      if_neg (fun h : i = m => disjoint_left.mp H.disj hm (h ▸ hi)),sub_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (H.pos i (subset_union_right hi)).ne'
  have hu := H.swap.le_end (g := g) (y := y) (by rw [hy,union_comm]) (fun i hi => (hb i hi).le)
  have hl := H.swap.le_end (g := fun i => -g i) (y := -y)
    (by rw [hy,union_comm,← sum_neg_distrib]; exact sum_congr rfl fun i _ => by
          rw [neg_mul,neg_smul]) (fun i hi => by rw [inner_neg_right,hb i hi,neg_zero])
  rw [pairing (A := A) (B := B) hy hx (subset_union_right hp) (subset_union_right hq)]
  have h1 := hu p hp
  have h2 := hu q hq
  have h3 := hl p hp
  have h4 := hl q hq
  linarith

/-- Opposite sides are at squared distance at least four. The bound is
strict unless the component is a pair. -/
theorem other_side {g : ι → ℝ} {x y : V} {m k p q : ι}
    (hy : y = ∑ i ∈ A ∪ B, (g i * u i) • r i) (hd : IsDiff r u (A ∪ B) y m k)
    (hx : IsDiff r u (A ∪ B) x p q) (hm : m ∈ A) (hk : k ∈ B) (hp : p ∈ A) (hq : q ∈ B) :
    4 ≤ ⟪y,x⟫ ∧ (2 < (A ∪ B).card → 4 < ⟪y,x⟫) := by
  have ha (i) (hi : i ∈ A) : u i * ⟪r i,y⟫ = -(if i = m then 1 else 0) := by
    rw [hd i (subset_union_left hi),
      if_neg (fun h : i = k => disjoint_left.mp H.disj hi (h ▸ hk)),zero_sub]
  have hb (i) (hi : i ∈ B) : u i * ⟪r i,y⟫ = if i = k then 1 else 0 := by
    rw [hd i (subset_union_right hi),
      if_neg (fun h : i = m => disjoint_left.mp H.disj hm (h ▸ hi)),sub_zero]
  have hu := H.le_end hy (fun i hi => by
    have h := ha i hi
    have hp := H.pos i (subset_union_left hi)
    by_contra hh
    push Not at hh
    have := mul_pos hp hh
    split_ifs at h <;> linarith)
  have hl := H.swap.le_end (g := fun i => -g i) (y := -y)
    (by rw [hy,union_comm,← sum_neg_distrib]; exact sum_congr rfl fun i _ => by
          rw [neg_mul,neg_smul]) (fun i hi => by
    rw [inner_neg_right]
    have h := hb i hi
    have hp := H.pos i (subset_union_right hi)
    by_contra hh
    push Not at hh
    have := mul_pos hp hh
    split_ifs at h <;> linarith)
  have hf := H.flux hy
  rw [sum_congr rfl ha,sum_neg_distrib,sum_ite_eq' _ m,if_pos hm] at hf
  have haU := subset_union_left (s₂ := B) H.am
  have hbU := subset_union_right (s₁ := A) H.bm
  have hne : a ≠ b := fun h => disjoint_left.mp H.disj H.am (h ▸ H.bm)
  have hc : -1 ≤ ⟪r a,r b⟫ := by
    have hs : 0 ≤ ⟪r a + r b,r a + r b⟫ := real_inner_self_nonneg
    rw [inner_add_left,inner_add_right,inner_add_right,H.unit a haU,H.unit b hbU,
      real_inner_comm (r a) (r b)] at hs
    linarith
  have hua := H.pos a haU
  have hub := H.pos b hbU
  have hab : u a + u b ≤ 1 := by
    rw [← sum_pair hne,← H.one]
    exact sum_le_sum_of_subset_of_nonneg (by simp [insert_subset_iff,haU,hbU])
      fun i hi _ => (H.pos i hi).le
  have hprod := mul_pos hua hub
  have hr := H.neg a haU b hbU hne
  have hgap : 1 ≤ (g b - g a) * (u a * u b) := by
    have hg : 0 < g b - g a := by
      by_contra hh
      push Not at hh
      have : 0 ≤ (g b - g a) * (u a * u b * ⟪r a,r b⟫) :=
        mul_nonneg_of_nonpos_of_nonpos hh (mul_nonpos_of_nonneg_of_nonpos hprod.le hr)
      linarith
    have := mul_le_mul_of_nonneg_left hc (mul_pos hg hprod).le
    nlinarith
  rw [pairing (A := A) (B := B) hy hx (subset_union_left hp) (subset_union_right hq)]
  have h1 := hu p hp
  have h2 := hl q hq
  have hg : 0 < g b - g a := by
    by_contra hh
    push Not at hh
    have := mul_nonpos_of_nonpos_of_nonneg hh hprod.le
    linarith
  have hq : u a * u b ≤ 1/4 := by nlinarith [sq_nonneg (u a - u b)]
  have h4 : 4 ≤ g b - g a := by nlinarith
  refine ⟨by linarith,fun hcard => ?_⟩
  have hlt : u a + u b < 1 := by
    obtain ⟨t,ht,htn⟩ := exists_mem_notMem_of_card_lt_card
      (show ({a,b} : Finset ι).card < (A ∪ B).card by rw [card_pair hne]; exact hcard)
    rw [← sum_pair hne,← H.one]
    exact sum_lt_sum_of_subset (by simp [insert_subset_iff,haU,hbU]) ht htn (H.pos t ht)
      fun i hi _ => (H.pos i hi).le
  have hq' : u a * u b < 1/4 := by nlinarith [sq_nonneg (u a - u b)]
  have : 4 < g b - g a := by nlinarith
  linarith

/-- For an antipodal pair the crossing product is exactly four. -/
theorem pair_side {g : ι → ℝ} {x y : V} {m k p q : ι}
    (hy : y = ∑ i ∈ A ∪ B, (g i * u i) • r i) (hd : IsDiff r u (A ∪ B) y m k)
    (hx : IsDiff r u (A ∪ B) x p q) (hm : m ∈ A) (hk : k ∈ B) (hp : p ∈ A) (hq : q ∈ B)
    (hc : (A ∪ B).card = 2) : ⟪y,x⟫ = 4 := by
  have haU := subset_union_left (s₂ := B) H.am
  have hbU := subset_union_right (s₁ := A) H.bm
  have hne : a ≠ b := fun h => disjoint_left.mp H.disj H.am (h ▸ H.bm)
  have hU : A ∪ B = {a,b} := (eq_of_subset_of_card_le
    (by simp [insert_subset_iff,haU,hbU]) (by rw [hc,card_pair hne])).symm
  have hA (i) (hi : i ∈ A) : i = a := by
    have h := subset_union_left (s₂ := B) hi
    rw [hU,mem_insert,mem_singleton] at h
    exact h.resolve_right fun e => disjoint_left.mp H.disj hi (e ▸ H.bm)
  have hB (i) (hi : i ∈ B) : i = b := by
    have h := subset_union_right (s₁ := A) hi
    rw [hU,mem_insert,mem_singleton] at h
    exact h.resolve_left fun e => disjoint_left.mp H.disj H.am (e ▸ hi)
  obtain rfl := hA m hm
  obtain rfl := hA p hp
  obtain rfl := hB k hk
  obtain rfl := hB q hq
  have h1 := H.one
  have h0 := H.zero
  rw [hU,sum_pair hne] at h1 h0
  have ha := congrArg (fun z => ⟪r p,z⟫) h0
  have hb := congrArg (fun z => ⟪r q,z⟫) h0
  simp only [inner_add_right,real_inner_smul_right,inner_zero_right,H.unit _ haU,
    H.unit _ hbU,mul_one] at ha hb
  rw [real_inner_comm] at hb
  have hs : u p * u p = u q * u q := by linear_combination u p * ha - u q * hb
  have hpq : u p = u q := by nlinarith [H.pos p haU,H.pos q hbU]
  have hr : ⟪r p,r q⟫ = -1 := by
    have := H.pos p haU
    rw [← hpq] at ha
    have h : u p * (1 + ⟪r p,r q⟫) = 0 := by linarith
    have := (mul_eq_zero.mp h).resolve_left this.ne'
    linarith
  have hf := H.flux hy
  rw [show A = {p} from eq_singleton_iff_unique_mem.mpr ⟨H.am,hA⟩,sum_singleton,
    hd p haU,if_neg hne,if_pos rfl,hr] at hf
  rw [pairing (A := A) (B := B) hy hx haU hbU]
  have hh : u p = 1/2 := by linarith
  rw [← hpq,hh] at hf
  linarith

end Cut
#print axioms Cut.pair_side
#print axioms Cut.same_side
#print axioms Cut.other_side

end ContactProofs.PaperA
