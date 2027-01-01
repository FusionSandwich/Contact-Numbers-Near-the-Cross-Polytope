/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.SectionData
import ContactProofs.PaperA.CriticalCenter
import ContactProofs.PaperA.CutFlow

/-! # Four outsiders attached to three critical components -/

open Classical Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

/-- The combinatorial and metric data of the last four outsiders. The map
`foot` sends a light vertex to the outsider through which it is attached. -/
structure FourData {d : ℕ} (Z O : Finset (E d)) (c : E d) where
  sphere : OnSphere Z c
  sep : Separated Z
  size : Z.card = d + 3
  count : (criticalParts (N Z)).card = 3
  four : O.card = 4
  touch : ∀ x ∈ O, ∀ y ∈ O, x ≠ y → dist x y = 1
  pos : ∀ x ∈ O, 0 < excess c x
  apart : ∀ x ∈ O, ∀ i : Z, 1 ≤ dist x i.val
  one : ∀ x ∈ O, ∀ C ∈ criticalParts (N Z), ∃! i : Z, i ∈ C ∧ dist x i.val ≠ 1
  cut : ∀ C ∈ criticalParts (N Z), ∃ A B : Finset Z, ∃ a ∈ A, ∃ b ∈ B,
    Disjoint A B ∧ A ∪ B = C ∧
    (∀ i ∈ A, ∀ j ∈ B, dist i.val j.val ≠ 1 → i = a ∧ j = b) ∧
    (O.filter fun x => ∃ i ∈ A, dist x i.val ≠ 1).card = 2
  foot : Z → E d
  foot_out : ∀ x ∈ O, ∀ i : Z, piece (N Z) i ∉ criticalParts (N Z) →
    dist x i.val ≠ 1 → foot i = x
  foot_edge : ∀ i j : Z, piece (N Z) i ∉ criticalParts (N Z) → dist i.val j.val ≠ 1 →
    foot i ∈ O → foot j = foot i
  anchors : Finset Z
  anchor_light : ∀ i ∈ anchors, piece (N Z) i ∉ criticalParts (N Z)
  anchor_touch : ∀ x ∈ O, ∀ i ∈ anchors, dist x i.val = 1
  spare : Z.card ≤ anchors.card + 8

namespace FourData
variable {d : ℕ} {Z O : Finset (E d)} {c : E d} (H : FourData Z O c)

/-- Vertices outside the critical components. -/
def light (_ : FourData Z O c) : Finset Z :=
  univ.filter fun i => piece (N Z) i ∉ criticalParts (N Z)

include H

theorem spans (v : E d) : ∃ w : Z → ℝ, v = ∑ i, w i • radial c i := by
  let K := Submodule.span ℝ (Set.range fun i : Z => radial c i)
  have hK : Kᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    refine H.sphere.determine H.sep (by rw [H.count,H.size]) fun i => ?_
    rw [inner_zero_left,real_inner_comm]
    exact Submodule.mem_orthogonal K x |>.mp hx _ (Submodule.subset_span ⟨i,rfl⟩)
  have ht : K = ⊤ := Submodule.orthogonal_eq_bot_iff.mp hK
  have hv : v ∈ K := by rw [ht]; exact Submodule.mem_top
  obtain ⟨w,hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv
  exact ⟨w,hw.symm⟩

def coord (v : E d) : Z → ℝ := (H.spans v).choose
theorem coord_spec (v : E d) : v = ∑ i, H.coord v i • radial c i := (H.spans v).choose_spec

/-- Contribution of a set of radial vectors to an inner product. -/
def term (C : Finset Z) (v w : E d) : ℝ := ∑ i ∈ C, H.coord v i * ⟪radial c i,w⟫

theorem row (u : Z → ℝ) (i : Z) :
    ((1 - N Z) *ᵥ u) i = ⟪radial c i,∑ j, u j • radial c j⟫ := by
  rw [inner_sum]
  simp only [Matrix.mulVec,dotProduct,real_inner_smul_right,H.sphere.radial_inner,shift_entry]
  exact sum_congr rfl fun j _ => mul_comm _ _

theorem split (v w : E d) : ⟪v,w⟫ =
    ∑ C ∈ criticalParts (N Z), H.term C v w + H.term H.light v w := by
  conv_lhs => lhs; rw [H.coord_spec v]
  rw [sum_inner]
  simp only [real_inner_smul_left,term]
  rw [← sum_biUnion (fun A ha B hb hn => crit_disjoint ha hb hn),
    ← sum_filter_add_sum_filter_not univ (fun i => piece (N Z) i ∈ criticalParts (N Z))]
  congr 1
  apply sum_congr _ fun _ _ => rfl
  ext i
  rw [mem_filter,mem_biUnion]
  constructor
  · rintro ⟨_,h⟩
    exact ⟨_,h,self_mem_piece _ _⟩
  · rintro ⟨C,hC,hi⟩
    refine ⟨mem_univ _,?_⟩
    rw [piece_eq (mem_filter.mp hC).1 hi]
    exact hC

theorem coordinate {x : E d} (hx : x ∈ O) (i : Z) :
    dist x i.val = 1 ↔ ⟪ray c x,radial c i⟫ = 1 :=
  (ray_contact (H.pos x hx) (H.sphere _ i.property)).2

theorem coordinate_le {x : E d} (hx : x ∈ O) (i : Z) : ⟪ray c x,radial c i⟫ ≤ 1 :=
  (ray_contact (H.pos x hx) (H.sphere _ i.property)).1.mp (H.apart x hx i)

theorem ray_dot {x y : E d} (hx : x ∈ O) (hy : y ∈ O) (hn : x ≠ y) :
    ⟪ray c x,ray c y⟫ = (excess c x)⁻¹ + (excess c y)⁻¹ := by
  have h := norm_sub_sq_real (x-c) (y-c)
  rw [sub_sub_sub_cancel_right,← dist_eq_norm,H.touch x hx y hy hn,← dist_eq_norm,
    ← dist_eq_norm] at h
  have h1 := H.pos x hx
  have h2 := H.pos y hy
  have he : excess c x * excess c y * ⟪ray c x,ray c y⟫ = excess c x + excess c y := by
    rw [mul_assoc,← real_inner_smul_right,← real_inner_smul_left,
      ray_scale h1,ray_scale h2,real_inner_smul_left,real_inner_smul_right,← mul_assoc,
      ← sq,Real.sq_sqrt (by norm_num)]
    unfold excess
    linarith
  field_simp
  linarith

theorem ray_norm {x : E d} (hx : x ∈ O) :
    ⟪ray c x,ray c x⟫ = (excess c x)⁻¹^2 + 2*(excess c x)⁻¹ := by
  have h1 := H.pos x hx
  have h := ray_length h1
  rw [real_inner_self_eq_norm_sq]
  field_simp
  linarith

/-- For four distinct outsiders the product of opposite differences vanishes. -/
theorem opposite {x y z w : E d} (hx : x ∈ O) (hy : y ∈ O) (hz : z ∈ O) (hw : w ∈ O)
    (h1 : x ≠ z) (h2 : x ≠ w) (h3 : y ≠ z) (h4 : y ≠ w) :
    ⟪ray c x - ray c y,ray c z - ray c w⟫ = 0 := by
  rw [inner_sub_left,inner_sub_right,inner_sub_right,H.ray_dot hx hz h1,H.ray_dot hx hw h2,
    H.ray_dot hy hz h3,H.ray_dot hy hw h4]
  ring

theorem light_orth {i j : Z} (hi : i ∈ H.light) (hj : j ∉ H.light) :
    ⟪radial c i,radial c j⟫ = 0 := by
  apply H.sphere.radial_orth H.sep (piece_mem _ i) (self_mem_piece _ i)
  intro h
  apply hj
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [piece_eq (piece_mem _ i) h]
  exact (mem_filter.mp hi).2

/-- Light parts attached to different outsiders are orthogonal. -/
theorem light_term {x y z w : E d} (hx : x ∈ O) (hy : y ∈ O) (hz : z ∈ O) (hw : w ∈ O)
    (h1 : x ≠ z) (h2 : x ≠ w) (h3 : y ≠ z) (h4 : y ≠ w) :
    H.term H.light (ray c x - ray c y) (ray c z - ray c w) = 0 := by
  let p := H.coord (ray c x - ray c y)
  let K := H.light.filter fun i => H.foot i = x ∨ H.foot i = y
  let L := H.light.filter fun i => ¬ (H.foot i = x ∨ H.foot i = y)
  let s := ∑ i ∈ L, p i • radial c i
  have hv {t : E d} (ht : t ∈ O) {i : Z} (hi : i ∈ H.light) (hf : H.foot i ≠ t) :
      ⟪ray c t,radial c i⟫ = 1 := by
    apply (H.coordinate ht i).mp
    by_contra h
    exact hf (H.foot_out t ht i (mem_filter.mp hi).2 h)
  have horth {i j : Z} (hi : i ∈ L) (hj : j ∉ L) : ⟪radial c i,radial c j⟫ = 0 := by
    obtain ⟨hiL,hif⟩ := mem_filter.mp hi
    by_cases hjL : j ∈ H.light
    · have hjf : H.foot j = x ∨ H.foot j = y := by
        by_contra h
        exact hj (mem_filter.mpr ⟨hjL,h⟩)
      rw [H.sphere.radial_inner]
      by_contra h
      have hd : dist j.val i.val ≠ 1 := fun h' => h (by rw [dist_comm,h']; norm_num)
      have hjO : H.foot j ∈ O := by rcases hjf with h|h <;> rw [h] <;> assumption
      have := H.foot_edge j i (mem_filter.mp hjL).2 hd hjO
      rw [this] at hif
      exact hif hjf
    · exact H.light_orth hiL hjL
  have hs0 : s = 0 := by
    have hh (i) (hi : i ∈ L) : ⟪radial c i,s⟫ = 0 := by
      have he : ⟪radial c i,s⟫ = ⟪radial c i,ray c x - ray c y⟫ := by
        conv_rhs => rw [H.coord_spec (ray c x - ray c y)]
        simp only [s,inner_sum]
        refine sum_subset (subset_univ _) fun j _ hj => ?_
        rw [real_inner_smul_right,horth hi hj,mul_zero]
      obtain ⟨hiL,hif⟩ := mem_filter.mp hi
      push Not at hif
      rw [he,inner_sub_right,real_inner_comm,hv hx hiL hif.1,real_inner_comm,hv hy hiL hif.2,
        sub_self]
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    conv_lhs => lhs; rw [show s = ∑ i ∈ L, p i • radial c i from rfl]
    rw [sum_inner]
    exact sum_eq_zero fun i hi => by rw [real_inner_smul_left,hh i hi,mul_zero]
  rw [term,← sum_filter_add_sum_filter_not H.light (fun i => H.foot i = x ∨ H.foot i = y)]
  have hL : (∑ i ∈ L, p i * ⟪radial c i,ray c z - ray c w⟫) = 0 := by
    have : (∑ i ∈ L, p i * ⟪radial c i,ray c z - ray c w⟫) = ⟪s,ray c z - ray c w⟫ := by
      simp only [s,sum_inner,real_inner_smul_left]
    rw [this,hs0,inner_zero_left]
  have hK : (∑ i ∈ K, p i * ⟪radial c i,ray c z - ray c w⟫) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    obtain ⟨hiL,hif⟩ := mem_filter.mp hi
    have hz' : H.foot i ≠ z := by rcases hif with h|h <;> rw [h] <;> assumption
    have hw' : H.foot i ≠ w := by rcases hif with h|h <;> rw [h] <;> assumption
    rw [inner_sub_right,real_inner_comm,hv hz hiL hz',real_inner_comm,hv hw hiL hw',
      sub_self,mul_zero]
  exact (congrArg₂ (· + ·) hK hL).trans (add_zero 0)

/-- The normalized positive relation of a critical component. -/
theorem relation {C : Finset Z} (hC : C ∈ criticalParts (N Z)) :
    ∃ u : Z → ℝ, (∀ i ∈ C, 0 < u i) ∧ ∑ i ∈ C, u i • radial c i = 0 ∧ ∑ i ∈ C, u i = 1 ∧
      ∀ f : Z → ℝ, ∑ i ∈ C, f i • radial c i = 0 →
        ∀ i ∈ C, ∀ j ∈ C, f i * u j = f j * u i := by
  obtain ⟨u,hs,hp,hk,hu⟩ := critical_generator H.sep hC
  have hne := component_nonempty (mem_filter.mp hC).1
  have hS : 0 < ∑ i ∈ C, u i := sum_pos hp hne
  have hz : ∑ i ∈ C, u i • radial c i = 0 := by
    have h := H.sphere.balance hk
    rw [← sum_subset (subset_univ C) (fun i _ hi => by rw [hs i hi,zero_smul])] at h
    have : ∑ i ∈ C, u i • radial c i = Real.sqrt 2 • ∑ i ∈ C, u i • (i.val - c) := by
      rw [smul_sum]
      exact sum_congr rfl fun i _ => by rw [radial,smul_comm]
    rw [this,h,smul_zero]
  refine ⟨fun i => (∑ j ∈ C, u j)⁻¹ * u i,fun i hi => mul_pos (inv_pos.mpr hS) (hp i hi),?_,?_,?_⟩
  · simp only [mul_smul,← smul_sum,hz,smul_zero]
  · rw [← mul_sum,inv_mul_cancel₀ hS.ne']
  · intro f hf i hi j hj
    let g : Z → ℝ := fun i => if i ∈ C then f i else 0
    have hg : (1 - N Z) *ᵥ g = 0 := by
      funext k
      have : ∑ j, g j • radial c j = 0 := by
        rw [← hf]
        have h := sum_subset (f := fun j => g j • radial c j) (subset_univ C)
          (fun j _ hj => by simp [g,hj])
        rw [← h]
        exact sum_congr rfl fun j hj => by simp [g,hj]
      rw [H.row,this,inner_zero_right,Pi.zero_apply]
    obtain ⟨a,ha⟩ := hu g (fun i hi => if_neg hi) hg
    have h1 := congrFun ha i
    have h2 := congrFun ha j
    simp only [g,if_pos hi,if_pos hj,Pi.smul_apply,smul_eq_mul] at h1 h2
    rw [h1,h2]
    ring

/-- The normalized equations at an attachment vertex. -/
theorem attach {C : Finset Z} (hC : C ∈ criticalParts (N Z)) {u : Z → ℝ}
    (hz : ∑ i ∈ C, u i • radial c i = 0) (h1 : ∑ i ∈ C, u i = 1) {x : E d} (hx : x ∈ O)
    {m : Z} (hm : m ∈ C) (hd : dist x m.val ≠ 1) :
    ∀ i ∈ C, u i * ⟪radial c i,ray c x⟫ = u i - if i = m then 1 else 0 := by
  have ho (i) (hi : i ∈ C) (hn : i ≠ m) : ⟪radial c i,ray c x⟫ = 1 := by
    rw [real_inner_comm]
    apply (H.coordinate hx i).mp
    by_contra h
    obtain ⟨k,_,hk⟩ := H.one x hx C hC
    exact hn ((hk i ⟨hi,h⟩).trans (hk m ⟨hm,hd⟩).symm)
  intro i hi
  by_cases h : i = m
  · subst i
    have hh := congrArg (fun v => ⟪v,ray c x⟫) hz
    simp only [sum_inner,real_inner_smul_left,inner_zero_left] at hh
    rw [← add_sum_erase _ _ hm] at hh h1
    rw [sum_congr rfl (fun i hi => by
      rw [ho i (mem_of_mem_erase hi) (ne_of_mem_erase hi),mul_one])] at hh
    rw [if_pos rfl]
    linarith
  · rw [ho i hi h,if_neg h,mul_one,sub_zero]

end FourData
#print axioms FourData.light_term
#print axioms FourData.attach

end ContactProofs.PaperA
