/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Values.Dependence
import ContactProofs.Values.Basics

/-! Next-values §2, the heavy-pair test. A small sphere in the
perpendicular bisector cannot have more than d separated sites. -/

open Finset Classical
open scoped RealInnerProductSpace
namespace ContactProofs.Values

variable {d : ℕ} {C : Finset (E d)} {x y : E d}

/-- The positive and negative parts of an affine dependence would have
the same resultant but strictly negative mutual inner product. -/
lemma obtuse_independent (v : E d → E d)
    (h : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → ⟪v a,v b⟫ < 0)
    {f : E d → ℝ} (hs : ∑ z ∈ C, f z = 0) (hv : ∑ z ∈ C, f z • v z = 0)
    (hne : ∃ z ∈ C, f z ≠ 0) : False := by
  have pos : ∃ a ∈ C, 0 < f a := by
    by_contra! hn
    obtain ⟨a,ha,he⟩ := hne
    have ht := sum_neg' hn ⟨a,ha,lt_of_le_of_ne (hn a ha) he⟩
    exact ht.ne hs
  have neg : ∃ b ∈ C, f b < 0 := by
    by_contra! hn
    obtain ⟨b,hb,he⟩ := hne
    have ht := sum_pos' hn ⟨b,hb,lt_of_le_of_ne (hn b hb) he.symm⟩
    exact ht.ne hs.symm
  obtain ⟨a,ha,ha'⟩ := pos
  obtain ⟨b,hb,hb'⟩ := neg
  let P (z : E d) := max (f z) 0
  let N (z : E d) := max (-f z) 0
  have he : ∑ z ∈ C, P z • v z = ∑ z ∈ C, N z • v z := by
    rw [← sub_eq_zero, ← sum_sub_distrib]
    refine Eq.trans (sum_congr rfl fun z _ => ?_) hv
    rw [← sub_smul]
    have : P z - N z = f z := by
      unfold P N
      rcases le_total (f z) 0 with h0 | h0
      · rw [max_eq_right h0, max_eq_left (neg_nonneg.mpr h0),zero_sub,neg_neg]
      · rw [max_eq_left h0, max_eq_right (neg_nonpos.mpr h0),sub_zero]
    rw [this]
  have hnp : ∀ i ∈ C, ∀ j ∈ C, ⟪P i • v i,N j • v j⟫ ≤ 0 := by
    intro i hi j hj
    rw [real_inner_smul_left, real_inner_smul_right]
    by_cases e : i = j
    · subst j
      rcases le_total (f i) 0 with hi' | hi'
      · simp [P,max_eq_right hi']
      · simp [N,max_eq_right (neg_nonpos.mpr hi')]
    exact mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _)
      (mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _) (h i hi j hj e).le)
  have hab : a ≠ b := by rintro rfl; linarith
  have hab' : ⟪P a • v a,N b • v b⟫ < 0 := by
    rw [real_inner_smul_left,real_inner_smul_right]
    have hp : 0 < P a := ha'.trans_le (le_max_left _ _)
    have hq : 0 < N b := (neg_pos.mpr hb').trans_le (le_max_left _ _)
    exact mul_neg_of_pos_of_neg hp (mul_neg_of_pos_of_neg hq (h a ha b hb hab))
  have ht : ⟪∑ i ∈ C, P i • v i, ∑ j ∈ C, N j • v j⟫ < 0 := by
    rw [sum_inner]
    simp_rw [inner_sum]
    exact sum_neg' (fun i hi => sum_nonpos (hnp i hi))
      ⟨a,ha,sum_neg' (hnp a ha) ⟨b,hb,hab'⟩⟩
  rw [he, real_inner_self_eq_norm_sq] at ht
  exact (sq_nonneg _).not_gt ht

lemma midpoint_radius (z : E d) (hx : dist x z = 1) (hy : dist y z = 1)
    (h : 2 < dist x y ^ 2) : ‖z - (1/2 : ℝ) • (x+y)‖ ^ 2 < 1/2 := by
  have h1 := congrArg (fun t : ℝ => t^2) hx
  have h2 := congrArg (fun t : ℝ => t^2) hy
  change dist x z ^ 2 = 1^2 at h1
  change dist y z ^ 2 = 1^2 at h2
  rw [dist_formula] at h h1 h2
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<1/2),
    mul_pow, norm_add_sq_real, real_inner_smul_right, inner_add_right,
    real_inner_comm x z, real_inner_comm y z]
  linarith

/-- More than d common contacts exclude squared distance greater than two. -/
lemma common_bound (sep : Separated C) (hc : d < C.card)
    (hx : ∀ z ∈ C, dist x z = 1) (hy : ∀ z ∈ C, dist y z = 1) :
    dist x y ^ 2 ≤ 2 := by
  by_contra! h
  have hf := fresh (fun z hz => (hx z hz).ge)
  obtain ⟨f,hs,hv,hn⟩ := dependence (insert x C) (by rw [card_insert_of_notMem hf]; omega)
  obtain ⟨c,p⟩ := potential hs hv
  have ex := p x
  have ey := p y
  have vanish (a : E d) (ha : ∀ z ∈ C, dist a z = 1) :
      ∑ z ∈ C, f z * (1 - dist a z ^ 2) = 0 :=
    sum_eq_zero (fun z hz => by rw [ha z hz]; ring)
  rw [sum_insert hf, vanish x hx, dist_self] at ex
  rw [sum_insert hf, vanish y hy, dist_comm y x] at ey
  have fx : f x = 0 := (mul_eq_zero.mp (by linarith : f x * dist x y ^ 2 = 0)).resolve_right
    (by linarith)
  rw [sum_insert hf,fx,zero_add] at hs
  rw [sum_insert hf,fx,zero_smul,zero_add] at hv
  let o := (1/2 : ℝ) • (x+y)
  refine obtuse_independent (C := C) (fun z => z-o) ?_ hs ?_ ?_
  · intro a ha b hb hne
    have ba : ‖a-o‖^2 < 1/2 := midpoint_radius a (hx a ha) (hy a ha) h
    have bb : ‖b-o‖^2 < 1/2 := midpoint_radius b (hx b hb) (hy b hb) h
    have hd : 1 ≤ dist (a-o) (b-o) := by rw [dist_sub_right]; exact sep ha hb hne
    have hh := dist_formula (a-o) (b-o)
    nlinarith only [hd,hh,ba,bb]
  · simp_rw [smul_sub]
    rw [sum_sub_distrib, ← sum_smul, hs,hv, zero_smul, sub_zero]
  · obtain ⟨z,hz,hnz⟩ := hn
    rcases mem_insert.mp hz with rfl | hz'
    · exact (hnz fx).elim
    · exact ⟨z,hz',hnz⟩

lemma light_sixteen (X : Finset (E 5)) (hX : X.card = 16) (hs : Separated X)
    (hdeg : ∀ x ∈ X, 10 ≤ degree X x) :
    ∀ x ∈ X, ∀ y ∈ X, dist x y ^ 2 ≤ 2 := by
  intro x hx y hy
  by_cases he : x = y
  · subst y; norm_num
  by_cases he' : dist x y = 1
  · rw [he']; norm_num
  let A := X.filter (fun z => dist x z = 1)
  let B := X.filter (fun z => dist y z = 1)
  have ha : A ⊆ X := filter_subset _ _
  have hb : B ⊆ X := filter_subset _ _
  have hu : insert x (insert y (A ∪ B)) ⊆ X := by
    intro z hz
    simp only [mem_insert, mem_union] at hz
    rcases hz with rfl | rfl | hz | hz
    · exact hx
    · exact hy
    · exact ha hz
    · exact hb hz
  have hn : x ∉ insert y (A ∪ B) := by simp [A,B,he,he',dist_comm y x]
  have hm : y ∉ A ∪ B := by simp [A,B,he']
  have ht := card_le_card hu
  rw [card_insert_of_notMem hn,card_insert_of_notMem hm,hX] at ht
  have h1 : 10 ≤ A.card := hdeg _ hx
  have h2 : 10 ≤ B.card := hdeg _ hy
  have hi := card_union_add_card_inter A B
  have hc : A ∩ B ⊆ X := fun _ hz => ha (mem_inter.mp hz).1
  apply common_bound (sep_sub hs hc) (by omega)
  · exact fun _ hz => (mem_filter.mp (mem_inter.mp hz).1).2
  · exact fun _ hz => (mem_filter.mp (mem_inter.mp hz).2).2

end ContactProofs.Values
