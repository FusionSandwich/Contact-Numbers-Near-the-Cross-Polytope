/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FiveInverse
import ContactProofs.PaperA.EnergyBound

/-! # Conditioning of the configurations of the table: the criterion

Theorem `th:conditioning`, the two exceptional configurations in dimension five. An integer left
inverse of the contact equations with small Euclidean norm bounds the strain from below. -/

open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA
open FiveConstant

variable {n : ℕ}

theorem tri_zero_of (f : Fin n → Fin 13) {z : Vel 5 n} (hz : z ∈ aligned fun i => exceptionPoint (f i))
    (a : Fin 15) : ∑ j, ∑ l, (tri a (f j) l : ℝ) * z j l = 0 := by
  by_cases h : (planes a).1 = (planes a).2
  · have h1 := congrArg (fun v : E 5 => v (planes a).1) (aligned_sum hz)
    simp only [PiLp.zero_apply] at h1
    rw [← h1]
    rw [show (∑ i, z i).ofLp (planes a).1 = ∑ i, (z i) (planes a).1 by simp]
    refine sum_congr rfl fun j _ => ?_
    simp [tri,h]
  · let w : Fin 5 → Fin 5 → ℝ := fun k l =>
      if k = (planes a).2 ∧ l = (planes a).1 then 1
      else if k = (planes a).1 ∧ l = (planes a).2 then -1 else 0
    have hw : ∀ k l, w k l = -w l k := by
      intro k l
      simp only [w]
      by_cases h1 : k = (planes a).2 ∧ l = (planes a).1
      · have : ¬ (l = (planes a).2 ∧ k = (planes a).1) := fun h2 => h (h1.2.symm.trans h2.1)
        rw [if_pos h1,if_neg this,if_pos ⟨h1.2,h1.1⟩]; norm_num
      · rw [if_neg h1]
        by_cases h2 : k = (planes a).1 ∧ l = (planes a).2
        · rw [if_pos h2,if_pos ⟨h2.2,h2.1⟩]
        · rw [if_neg h2,if_neg fun h3 => h2 ⟨h3.2,h3.1⟩,if_neg fun h3 => h1 ⟨h3.2,h3.1⟩]; norm_num
    have h1 := (Submodule.mem_orthogonal _ _).mp hz
      (WithLp.toLp 2 fun i => skewMap w (exceptionPoint (f i)))
      ⟨0,skewMap w,skewMap_skew w hw,fun i => (zero_add _).symm⟩
    rw [PiLp.inner_apply] at h1
    have h2 := congrArg (fun t => t * (10 * Real.sqrt 2)) h1
    simp only [zero_mul,sum_mul] at h2
    rw [← h2]
    refine sum_congr rfl fun j _ => ?_
    change _ = ⟪skewMap w (exceptionPoint (f j)), z j⟫ * _
    rw [PiLp.inner_apply,sum_mul]
    refine sum_congr rfl fun l _ => ?_
    simp only [RCLike.inner_apply,conj_trivial]
    rw [skewMap_apply]
    have hs : Real.sqrt 2 ≠ 0 := by positivity
    have h3 : (∑ m, w l m * exceptionPoint (f j) m) * (10*Real.sqrt 2) = tri a (f j) l := by
      rw [sum_mul]
      have h4 (m : Fin 5) : w l m * exceptionPoint (f j) m * (10*Real.sqrt 2) =
          w l m * exceptionRows (f j) m := by
        rw [exceptionPoint,site_apply]; field_simp
      rw [sum_congr rfl fun m _ => h4 m]
      simp only [w,tri,if_neg h]
      by_cases h5 : l = (planes a).2
      · have h6 : l ≠ (planes a).1 := fun h6 => h (h6.symm.trans h5)
        simp [h5,Ne.symm h]
      · by_cases h6 : l = (planes a).1
        · simp [h6,h]
        · simp [h5,h6]
    rw [← h3]; ring

/-- Both ends of the contact `e` occur in the family. -/
def Inside (f : Fin n → Fin 13) (e : Fin 57) : Prop :=
  (∃ a, f a = (edges e).1) ∧ ∃ b, f b = (edges e).2

instance (f : Fin n → Fin 13) (e : Fin 57) : Decidable (Inside f e) := by
  unfold Inside; infer_instance

/-- Rows of a left inverse for the point `i`, with bounds for their Euclidean norms. -/
def LeftRows (f : Fin n → Fin 13) (i : Fin n) (D : Fin 5 → ℤ) (R : Fin 5 → Fin 57 → ℤ)
    (C : Fin 5 → Fin 15 → ℤ) (c : Fin 5 → ℕ) : Prop :=
  ∀ k, 0 < D k ∧ 100000 * ∑ e, R k e^2 ≤ c k * D k^2 ∧ (∀ e, ¬ Inside f e → R k e = 0) ∧
    ∀ j l, (if i = j ∧ k = l then D k else 0) =
      ∑ e, R k e * co e (f j) l + ∑ a, C k a * tri a (f j) l

instance (f : Fin n → Fin 13) (i D R C c) : Decidable (LeftRows f i D R C c) := by
  unfold LeftRows; infer_instance

theorem edges_lt : ∀ e, (edges e).1 < (edges e).2 := by decide +kernel
theorem edges_injective : Function.Injective edges := by decide +kernel

/-- The contact equations of the table are part of the strain. -/
theorem table_strain (f : Fin n → Fin 13) (v : E 5 → E 5) : 2 * ∑ e, (if Inside f e then
    ⟪exceptionPoint (edges e).1 - exceptionPoint (edges e).2,
      v (exceptionPoint (edges e).1) - v (exceptionPoint (edges e).2)⟫^2 else 0) ≤
    strain (exceptionSet f) v := by
  classical
  have hinj : Function.Injective exceptionPoint := (image_packing exception_sep).1
  let T := univ.filter fun e => Inside f e
  let A : Fin 57 → E 5 × E 5 := fun e => (exceptionPoint (edges e).1,exceptionPoint (edges e).2)
  let B : Fin 57 → E 5 × E 5 := fun e => (exceptionPoint (edges e).2,exceptionPoint (edges e).1)
  have hA : Function.Injective A := fun a b h => edges_injective
    (Prod.ext (hinj (Prod.mk.inj h).1) (hinj (Prod.mk.inj h).2))
  have hB : Function.Injective B := fun a b h => edges_injective
    (Prod.ext (hinj (Prod.mk.inj h).2) (hinj (Prod.mk.inj h).1))
  have hd : Disjoint (T.image A) (T.image B) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨a,-,rfl⟩ := mem_image.mp hx
    obtain ⟨b,-,h⟩ := mem_image.mp hy
    have h1 := hinj (Prod.mk.inj h).1
    have h2 := hinj (Prod.mk.inj h).2
    have h3 := edges_lt a
    rw [← h1,← h2] at h3
    exact (edges_lt b).not_gt h3
  have hm (e) (he : e ∈ T) : exceptionPoint (edges e).1 ∈ exceptionSet f ∧
      exceptionPoint (edges e).2 ∈ exceptionSet f := by
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := (mem_filter.mp he).2
    exact ⟨mem_image.mpr ⟨a,mem_univ _,by rw [ha]⟩,mem_image.mpr ⟨b,mem_univ _,by rw [hb]⟩⟩
  have hs : T.image A ∪ T.image B ⊆ (exceptionSet f).offDiag := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · obtain ⟨e,he,rfl⟩ := mem_image.mp h
      exact mem_offDiag.mpr ⟨(hm e he).1,(hm e he).2,fun h => (edges_contact e).1 (hinj h)⟩
    · obtain ⟨e,he,rfl⟩ := mem_image.mp h
      exact mem_offDiag.mpr ⟨(hm e he).2,(hm e he).1,fun h => (edges_contact e).1 (hinj h).symm⟩
  have h1 (e) : dist (exceptionPoint (edges e).1) (exceptionPoint (edges e).2) = 1 :=
    (exception_contact _ _).mpr (edges_contact e).2
  unfold strain
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg hs fun a _ _ => by
    split_ifs <;> positivity)
  rw [sum_union hd,sum_image fun a _ b _ h => hA h,sum_image fun a _ b _ h => hB h,← sum_filter,
    two_mul]
  congr 1 <;> refine sum_congr rfl fun e _ => ?_
  · simp only [A]; rw [if_pos (h1 e)]
  · simp only [B]
    rw [if_pos (by rw [dist_comm]; exact h1 e),← neg_sub (exceptionPoint (edges e).1),
      ← neg_sub (v (exceptionPoint (edges e).1)),inner_neg_neg]

theorem table_bound {f : Fin n → Fin 13} (hf : Function.Injective f) {D : Fin n → Fin 5 → ℤ}
    {R : Fin n → Fin 5 → Fin 57 → ℤ} {C : Fin n → Fin 5 → Fin 15 → ℤ} {c : Fin n → Fin 5 → ℕ}
    (h : ∀ i, LeftRows f i (D i) (R i) (C i) (c i)) (hc : ∑ i, ∑ k, c i k ≤ 32000) :
    EnergyBound (exceptionSet f) 32 := by
  intro v
  let p : Fin n → E 5 := fun i => exceptionPoint (f i)
  let w : Vel 5 n := WithLp.toLp 2 fun i => v (p i)
  obtain ⟨t,ht,z,hz,hw⟩ := (trivialSpace p).exists_add_mem_mem_orthogonal w
  obtain ⟨b,W,hW,hb⟩ := ht
  have hinj : Function.Injective p := (image_packing exception_sep).1.comp hf
  have hzi (i) : v (p i) - (b + W (p i)) = z i := by
    have h1 : w i = t i + z i := by rw [hw]; rfl
    have h2 : t i = b + W (p i) := hb i
    change w i - _ = _
    rw [h1,h2,add_sub_cancel_left]
  refine ⟨b,W,hW,?_⟩
  rw [exceptionSet,sum_image fun a _ b _ h => hinj h]
  change ∑ i, ‖v (p i) - (b + W (p i))‖^2 ≤ _
  rw [sum_congr rfl fun i _ => by rw [hzi]]
  have r2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  let g : Fin 57 → ℝ := fun e => if Inside f e then
    ⟪exceptionPoint (edges e).1 - exceptionPoint (edges e).2,
      v (exceptionPoint (edges e).1) - v (exceptionPoint (edges e).2)⟫ else 0
  have hg : 2 * ∑ e, g e^2 ≤ strain (exceptionSet f) v := by
    refine le_trans (le_of_eq ?_) (table_strain f v)
    refine congrArg (fun t : ℝ => 2*t) (sum_congr rfl fun e _ => ?_)
    simp only [g]
    by_cases he : Inside f e
    · rw [if_pos he,if_pos he]
    · rw [if_neg he,if_neg he,zero_pow two_ne_zero]
  -- the contact equations in coordinates
  have hL (e) (he : Inside f e) : ∑ j, ∑ l, (co e (f j) l : ℝ) * (Real.sqrt 2 * z j l) = 20*g e := by
    obtain ⟨⟨a,ha⟩,⟨b',hb'⟩⟩ := he
    have e1 : g e = ⟪p a - p b', z a - z b'⟫ := by
      simp only [g]
      rw [if_pos ⟨⟨a,ha⟩,⟨b',hb'⟩⟩,← ha,← hb',← hzi a,← hzi b']
      change ⟪p a - p b', v (p a) - v (p b')⟫ = _
      have h2 : v (p a) - (b + W (p a)) - (v (p b') - (b + W (p b'))) =
          (v (p a) - v (p b')) - W (p a - p b') := by rw [map_sub]; abel
      have h3 : ⟪p a - p b', W (p a - p b')⟫ = 0 := by rw [real_inner_comm]; exact hW _
      rw [h2,inner_sub_right (p a - p b') (v (p a) - v (p b')),h3,sub_zero]
    rw [e1,PiLp.inner_apply,mul_sum,sum_comm]
    refine sum_congr rfl fun l _ => ?_
    simp only [co]
    push_cast
    have key : ∀ j, ((if (edges e).1 = f j then (1:ℝ) else 0) - (if (edges e).2 = f j then 1 else 0)) *
        ((exceptionRows (edges e).1 l : ℝ) - exceptionRows (edges e).2 l) * (Real.sqrt 2 * z j l) =
        (if a = j then ((exceptionRows (edges e).1 l : ℝ) - exceptionRows (edges e).2 l) * (Real.sqrt 2 * z j l) else 0) -
        (if b' = j then ((exceptionRows (edges e).1 l : ℝ) - exceptionRows (edges e).2 l) * (Real.sqrt 2 * z j l) else 0) := by
      intro j
      have q1 : ((edges e).1 = f j) ↔ a = j := by rw [← ha]; exact hf.eq_iff
      have q2 : ((edges e).2 = f j) ↔ b' = j := by rw [← hb']; exact hf.eq_iff
      simp only [q1,q2]
      split_ifs <;> ring
    rw [sum_congr rfl fun j _ => key j,sum_sub_distrib,sum_ite_eq,sum_ite_eq,
      if_pos (mem_univ _),if_pos (mem_univ _)]
    simp only [RCLike.inner_apply,conj_trivial,PiLp.sub_apply,p,exceptionPoint,site_apply]
    rw [ha,hb']
    have r0 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
    linear_combination 10*((exceptionRows (edges e).1 l : ℝ) - exceptionRows (edges e).2 l)*
      (z a l - z b' l)*r2
  -- one coordinate
  have hrow (i k) : 2*(z i k)^2 ≤ (c i k : ℝ)/1000*(4*∑ e, g e^2) := by
    obtain ⟨hD,hn,h0,hI⟩ := h i k
    have hD' : (0:ℝ) < D i k := by exact_mod_cast hD
    have key : (D i k : ℝ) * (Real.sqrt 2 * z i k) = ∑ e, (R i k e : ℝ) * (20*g e) := by
      have h1 : (D i k : ℝ) * (Real.sqrt 2 * z i k) =
          ∑ j, ∑ l, (if i = j ∧ k = l then (D i k : ℝ) else 0) * (Real.sqrt 2 * z j l) := by
        rw [sum_eq_single i (fun j _ hj => sum_eq_zero fun l _ => by
            rw [if_neg fun h => hj h.1.symm,zero_mul]) (by simp),
          sum_eq_single k (fun l _ hl => by rw [if_neg fun h => hl h.2.symm,zero_mul]) (by simp),
          if_pos ⟨rfl,rfl⟩]
      have h2 (j l) : (if i = j ∧ k = l then (D i k : ℝ) else 0) =
          ∑ e, (R i k e : ℝ) * co e (f j) l + ∑ a, (C i k a : ℝ) * tri a (f j) l := by
        exact_mod_cast hI j l
      have h3 : ∑ j, ∑ l, (∑ a, (C i k a : ℝ) * tri a (f j) l) * (Real.sqrt 2 * z j l) = 0 := by
        have : ∀ a, ∑ j, ∑ l, (C i k a : ℝ) * tri a (f j) l * (Real.sqrt 2 * z j l) = 0 := by
          intro a
          have h4 := tri_zero_of f hz a
          have h5 : ∑ j, ∑ l, (C i k a : ℝ) * tri a (f j) l * (Real.sqrt 2 * z j l) =
              C i k a * Real.sqrt 2 * ∑ j, ∑ l, (tri a (f j) l : ℝ) * z j l := by
            simp only [mul_sum]
            exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => by ring
          rw [h5,h4,mul_zero]
        simp only [sum_mul]
        rw [sum_congr rfl fun j _ => sum_comm,sum_comm]
        exact sum_eq_zero fun a _ => this a
      have h6 : ∑ j, ∑ l, (∑ e, (R i k e : ℝ) * co e (f j) l) * (Real.sqrt 2 * z j l) =
          ∑ e, (R i k e : ℝ) * (20*g e) := by
        simp only [sum_mul]
        rw [sum_congr rfl fun j _ => sum_comm,sum_comm]
        refine sum_congr rfl fun e _ => ?_
        by_cases he : Inside f e
        · rw [← hL e he,mul_sum]
          refine sum_congr rfl fun j _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun l _ => by ring
        · rw [h0 e he]; simp
      rw [h1]
      simp only [h2,add_mul,sum_add_distrib]
      rw [h3,h6,add_zero]
    have h7 := sum_mul_sq_le_sq_mul_sq univ (fun e => (R i k e : ℝ)) fun e => 20*g e
    rw [← key] at h7
    have h8 : ∑ e, (20*g e)^2 = 400*∑ e, g e^2 := by
      rw [mul_sum]; exact sum_congr rfl fun e _ => by ring
    have h9 : (100000:ℝ) * ∑ e, (R i k e : ℝ)^2 ≤ c i k * (D i k : ℝ)^2 := by exact_mod_cast hn
    have hG : 0 ≤ ∑ e, g e^2 := sum_nonneg fun _ _ => sq_nonneg _
    rw [h8] at h7
    have h10 := mul_le_mul_of_nonneg_right h9 hG
    have h11 : (D i k : ℝ)^2*(2*(z i k)^2) ≤ (D i k : ℝ)^2*((c i k : ℝ)/1000*(4*∑ e, g e^2)) := by
      have : ((D i k : ℝ) * (Real.sqrt 2 * z i k))^2 = (D i k : ℝ)^2*(2*(z i k)^2) := by
        linear_combination (D i k : ℝ)^2*(z i k)^2*r2
      rw [← this]
      nlinarith
    exact le_of_mul_le_mul_left h11 (by positivity)
  have hG : 0 ≤ ∑ e, g e^2 := sum_nonneg fun _ _ => sq_nonneg _
  have h1 : 2*∑ i, ‖z i‖^2 ≤ (∑ i, ∑ k, (c i k : ℝ))/1000*(4*∑ e, g e^2) := by
    rw [mul_sum,sum_div,sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [EuclideanSpace.real_norm_sq_eq,mul_sum,sum_div,sum_mul]
    exact sum_le_sum fun k _ => hrow i k
  have h2 : (∑ i, ∑ k, (c i k : ℝ)) ≤ 32000 := by exact_mod_cast hc
  have h3 : (∑ i, ∑ k, (c i k : ℝ))/1000 ≤ 32 := by linarith
  have h4 := mul_le_mul_of_nonneg_right h3 (by linarith : 0 ≤ 4*∑ e, g e^2)
  change _ ≤ 32*strain (exceptionSet f) v
  linarith

#print axioms table_bound
end ContactProofs.PaperA
