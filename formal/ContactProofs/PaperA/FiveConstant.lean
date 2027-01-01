/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FiveList
import ContactProofs.PaperA.Align

/-! # The displacement constant for thirteen points in dimension five: the criterion

Corollary `cor:fiveconstant`. The contact equations of the thirteen points have an integer left
inverse on aligned displacements; the largest one-sided row sum is below 15/7. -/

open Finset
namespace ContactProofs.PaperA
namespace FiveConstant

def edges : Fin 57 → Fin 13 × Fin 13 := ![(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,10),(0,11),
  (0,12),(1,2),(1,3),(1,4),(1,5),(1,8),(1,9),(1,10),(1,11),(1,12),(2,4),(2,5),(2,6),(2,8),(2,10),
  (2,11),(2,12),(3,4),(3,5),(3,7),(3,9),(3,10),(3,11),(3,12),(4,6),(4,9),(4,10),(4,11),(4,12),
  (5,7),(5,8),(5,10),(5,11),(5,12),(6,7),(6,8),(6,9),(6,10),(6,11),(7,8),(7,9),(7,10),(7,11),
  (8,9),(8,10),(8,11),(9,10),(9,11),(10,12)]

theorem edges_contact : ∀ e, (edges e).1 ≠ (edges e).2 ∧ rawSq (edges e).1 (edges e).2 = 200 := by
  decide +kernel

/-- Coefficient of the coordinate `l` of the point `j` in the contact equation `e`. -/
def co (e : Fin 57) (j : Fin 13) (l : Fin 5) : ℤ :=
  ((if (edges e).1 = j then 1 else 0) - (if (edges e).2 = j then 1 else 0)) *
    (exceptionRows (edges e).1 l - exceptionRows (edges e).2 l)

def planes : Fin 15 → Fin 5 × Fin 5 := ![(0,0),(1,1),(2,2),(3,3),(4,4),
  (0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

/-- The translations and the rotations of the coordinate planes. -/
def tri (a : Fin 15) (j : Fin 13) (l : Fin 5) : ℤ :=
  if (planes a).1 = (planes a).2 then (if l = (planes a).1 then 1 else 0)
  else if l = (planes a).2 then exceptionRows j (planes a).1
  else if l = (planes a).1 then -exceptionRows j (planes a).2 else 0

/-- One point's rows of the left inverse, with the bound for the one-sided row sums. -/
def Inverse (D : Fin 5 → ℤ) (i : Fin 13) (R : Fin 5 → Fin 57 → ℤ) (C : Fin 5 → Fin 15 → ℤ) : Prop :=
  ∀ k, 0 < D k ∧ 70 * ∑ e, max 0 (R k e) ≤ 15 * D k ∧ 70 * ∑ e, max 0 (-R k e) ≤ 15 * D k ∧
    ∀ j l, (if i = j ∧ k = l then D k else 0) = ∑ e, R k e * co e j l + ∑ a, C k a * tri a j l

instance (D i R C) : Decidable (Inverse D i R C) := by unfold Inverse; infer_instance

noncomputable section
open scoped RealInnerProductSpace

/-- Coordinates of an aligned displacement satisfy the fifteen linear equations. -/
theorem tri_zero {z : Vel 5 13} (hz : z ∈ aligned exceptionPoint) (a : Fin 15) :
    ∑ j, ∑ l, (tri a j l : ℝ) * z j l = 0 := by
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
      (WithLp.toLp 2 fun i => skewMap w (exceptionPoint i))
      ⟨0,skewMap w,skewMap_skew w hw,fun i => (zero_add _).symm⟩
    rw [PiLp.inner_apply] at h1
    have h2 := congrArg (fun t => t * (10 * Real.sqrt 2)) h1
    simp only [zero_mul,sum_mul] at h2
    rw [← h2]
    refine sum_congr rfl fun j _ => ?_
    change _ = ⟪skewMap w (exceptionPoint j), z j⟫ * _
    rw [PiLp.inner_apply,sum_mul]
    refine sum_congr rfl fun l _ => ?_
    simp only [RCLike.inner_apply,conj_trivial]
    rw [skewMap_apply]
    have hs : Real.sqrt 2 ≠ 0 := by positivity
    have h3 : (∑ m, w l m * exceptionPoint j m) * (10*Real.sqrt 2) = tri a j l := by
      rw [sum_mul]
      have h4 (m : Fin 5) : w l m * exceptionPoint j m * (10*Real.sqrt 2) =
          w l m * exceptionRows j m := by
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

theorem bound {D : Fin 5 → ℤ} {i : Fin 13} {R : Fin 5 → Fin 57 → ℤ} {C : Fin 5 → Fin 15 → ℤ}
    (h : Inverse D i R C) {z : Vel 5 13} (hz : z ∈ aligned exceptionPoint) {δ U : ℝ} (hδ : 0 ≤ δ)
    (hU : ∀ j l, |Real.sqrt 2 * z j l| ≤ U)
    (hx : ∀ e, 1 ≤ dist (exceptionPoint (edges e).1 + z (edges e).1)
        (exceptionPoint (edges e).2 + z (edges e).2)^2 ∧
      dist (exceptionPoint (edges e).1 + z (edges e).1)
        (exceptionPoint (edges e).2 + z (edges e).2)^2 ≤ 1 + δ) (k : Fin 5) :
    |Real.sqrt 2 * z i k| ≤ 15/7*(δ + 10*U^2) := by
  obtain ⟨hD,hp,hm,hI⟩ := h k
  let y : Fin 13 → Fin 5 → ℝ := fun j l => Real.sqrt 2 * z j l
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  -- the contact equations
  let q : Fin 57 → ℝ := fun e => (∑ l, (y (edges e).1 l - y (edges e).2 l)^2)/2
  let r : Fin 57 → ℝ := fun e => dist (exceptionPoint (edges e).1 + z (edges e).1)
    (exceptionPoint (edges e).2 + z (edges e).2)^2 - 1
  have hL (e : Fin 57) : ∑ j, ∑ l, (co e j l : ℝ) * y j l = 10*(r e - q e) := by
    have h1 : ∑ j, ∑ l, (co e j l : ℝ) * y j l =
        ∑ l, ((exceptionRows (edges e).1 l : ℝ) - exceptionRows (edges e).2 l) *
          (y (edges e).1 l - y (edges e).2 l) := by
      rw [sum_comm]
      refine sum_congr rfl fun l _ => ?_
      simp only [co]
      push_cast
      have : ∀ j, ((if (edges e).1 = j then (1:ℝ) else 0) - (if (edges e).2 = j then 1 else 0)) *
          ((exceptionRows (edges e).1 l : ℝ) - exceptionRows (edges e).2 l) * y j l =
          (if (edges e).1 = j then ((exceptionRows (edges e).1 l : ℝ) - exceptionRows (edges e).2 l) * y j l else 0) -
          (if (edges e).2 = j then ((exceptionRows (edges e).1 l : ℝ) - exceptionRows (edges e).2 l) * y j l else 0) := by
        intro j; split_ifs <;> ring
      rw [sum_congr rfl fun j _ => this j,sum_sub_distrib,sum_ite_eq,sum_ite_eq,
        if_pos (mem_univ _),if_pos (mem_univ _)]
      ring
    have h2 : dist (exceptionPoint (edges e).1 + z (edges e).1)
        (exceptionPoint (edges e).2 + z (edges e).2)^2 =
        (∑ l, ((exceptionRows (edges e).1 l : ℝ)/10 + y (edges e).1 l -
          ((exceptionRows (edges e).2 l : ℝ)/10 + y (edges e).2 l))^2)/2 := by
      have h3 (j : Fin 13) : exceptionPoint j + z j =
          site fun l => (exceptionRows j l : ℝ)/10 + y j l := by
        ext l
        rw [PiLp.add_apply,exceptionPoint,site_apply,site_apply]
        have : Real.sqrt 2 ≠ 0 := by positivity
        simp only [y]
        field_simp
      rw [h3,h3,site_dist_sq]
    have h4 : (200:ℝ) = ∑ l, ((exceptionRows (edges e).1 l : ℝ) - exceptionRows (edges e).2 l)^2 := by
      have := (edges_contact e).2
      rw [rawSq] at this
      exact_mod_cast this.symm
    simp only [r,q]
    rw [h1,h2]
    rw [show (10:ℝ)*((∑ l, ((exceptionRows (edges e).1 l : ℝ)/10 + y (edges e).1 l -
          ((exceptionRows (edges e).2 l : ℝ)/10 + y (edges e).2 l))^2)/2 - 1 -
          (∑ l, (y (edges e).1 l - y (edges e).2 l)^2)/2) =
        5*(∑ l, ((exceptionRows (edges e).1 l : ℝ)/10 + y (edges e).1 l -
          ((exceptionRows (edges e).2 l : ℝ)/10 + y (edges e).2 l))^2) - (1/20)*200 -
          5*(∑ l, (y (edges e).1 l - y (edges e).2 l)^2) by ring,h4,mul_sum,mul_sum,mul_sum,
      ← sum_sub_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun l _ => ?_
    ring
  have hr (e) : 0 ≤ r e ∧ r e ≤ δ := ⟨by linarith [(hx e).1],by linarith [(hx e).2]⟩
  have hU0 : 0 ≤ U := (abs_nonneg _).trans (hU 0 0)
  have hq (e) : 0 ≤ q e ∧ q e ≤ 10*U^2 := by
    refine ⟨div_nonneg (sum_nonneg fun l _ => sq_nonneg _) (by norm_num),?_⟩
    have : ∀ l ∈ (univ : Finset (Fin 5)), (y (edges e).1 l - y (edges e).2 l)^2 ≤ 4*U^2 := by
      intro l _
      have h1 := abs_le.mp (hU (edges e).1 l)
      have h2 := abs_le.mp (hU (edges e).2 l)
      have h3 := sq_le_sq' (a := y (edges e).1 l - y (edges e).2 l) (b := 2*U)
        (by change _ ≤ Real.sqrt 2 * _ - Real.sqrt 2 * _; linarith)
        (by change Real.sqrt 2 * _ - Real.sqrt 2 * _ ≤ _; linarith)
      linarith
    have h1 := sum_le_sum this
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h1
    simp only [q]
    push_cast at h1
    linarith
  -- the left inverse
  have key : (D k : ℝ) * y i k = ∑ e, (R k e : ℝ) * (10*(r e - q e)) := by
    have h1 : (D k : ℝ) * y i k = ∑ j, ∑ l, (if i = j ∧ k = l then (D k : ℝ) else 0) * y j l := by
      rw [sum_eq_single i (fun j _ hj => sum_eq_zero fun l _ => by
          rw [if_neg fun h => hj h.1.symm,zero_mul]) (by simp),
        sum_eq_single k (fun l _ hl => by rw [if_neg fun h => hl h.2.symm,zero_mul]) (by simp),
        if_pos ⟨rfl,rfl⟩]
    have h2 (j l) : (if i = j ∧ k = l then (D k : ℝ) else 0) =
        ∑ e, (R k e : ℝ) * co e j l + ∑ a, (C k a : ℝ) * tri a j l := by exact_mod_cast hI j l
    have h3 : ∑ j, ∑ l, (∑ a, (C k a : ℝ) * tri a j l) * y j l = 0 := by
      have : ∀ a, ∑ j, ∑ l, (C k a : ℝ) * tri a j l * y j l = 0 := by
        intro a
        have h4 := tri_zero hz a
        have h5 : ∑ j, ∑ l, (C k a : ℝ) * tri a j l * y j l =
            C k a * Real.sqrt 2 * ∑ j, ∑ l, (tri a j l : ℝ) * z j l := by
          simp only [mul_sum]
          exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => by simp only [y]; ring
        rw [h5,h4,mul_zero]
      simp only [sum_mul]
      rw [sum_congr rfl fun j _ => sum_comm,sum_comm]
      exact sum_eq_zero fun a _ => this a
    have h6 : ∑ j, ∑ l, (∑ e, (R k e : ℝ) * co e j l) * y j l =
        ∑ e, (R k e : ℝ) * (10*(r e - q e)) := by
      simp only [sum_mul]
      rw [sum_congr rfl fun j _ => sum_comm,sum_comm]
      refine sum_congr rfl fun e _ => ?_
      rw [← hL e,mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun l _ => by ring
    rw [h1]
    simp only [h2,add_mul,sum_add_distrib]
    rw [h3,h6,add_zero]
  have hp' : 70 * ∑ e, max 0 (R k e : ℝ) ≤ 15 * D k := by exact_mod_cast hp
  have hm' : 70 * ∑ e, max 0 (-R k e : ℝ) ≤ 15 * D k := by exact_mod_cast hm
  have hD' : (0:ℝ) < D k := by exact_mod_cast hD
  have est (S : Fin 57 → ℝ) (hS : 70 * ∑ e, max 0 (S e) ≤ 15 * D k)
      (hS' : 70 * ∑ e, max 0 (-S e) ≤ 15 * D k) :
      ∑ e, S e * (10*(r e - q e)) ≤ D k * (15/7*(δ + 10*U^2)) := by
    have h1 : ∑ e, S e * (10*(r e - q e)) ≤
        ∑ e, (max 0 (S e) * (10*δ) + max 0 (-S e) * (10*(10*U^2))) := by
      refine sum_le_sum fun e _ => ?_
      obtain ⟨a1,a2⟩ := hr e
      obtain ⟨b1,b2⟩ := hq e
      rcases le_total 0 (S e) with h | h
      · rw [max_eq_right h,max_eq_left (by linarith)]
        nlinarith [mul_nonneg h b1,mul_le_mul_of_nonneg_left a2 h]
      · rw [max_eq_left h,max_eq_right (by linarith)]
        nlinarith [mul_nonneg (neg_nonneg.mpr h) a1,mul_le_mul_of_nonneg_left b2 (neg_nonneg.mpr h)]
    refine h1.trans ?_
    rw [sum_add_distrib,← sum_mul,← sum_mul]
    have h2 := mul_le_mul_of_nonneg_right hS hδ
    have h3 := mul_le_mul_of_nonneg_right hS' (by positivity : 0 ≤ 10*U^2)
    linarith
  rw [abs_le]
  constructor
  · have h1 := est (fun e => -(R k e : ℝ)) hm' (by simpa using hp')
    simp only [neg_mul,sum_neg_distrib] at h1
    rw [← key,← mul_neg] at h1
    have := le_of_mul_le_mul_left h1 hD'
    change _ ≤ y i k
    linarith
  · have h1 := est (fun e => (R k e : ℝ)) hp' hm'
    rw [← key] at h1
    exact le_of_mul_le_mul_left h1 hD'

end
end FiveConstant
end ContactProofs.PaperA
