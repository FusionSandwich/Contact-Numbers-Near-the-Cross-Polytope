/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.ListModels

/-! # Infinitesimal rigidity: definitions, the cross-polytope, caps and hybrids

This is Section `sec:rigidity`. A motion assigns a velocity to every point and
preserves all contact distances to first order. -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ}

/-- Equation `eq:motion`. Only the velocities at points of `X` matter. -/
def Motion (X : Finset (E d)) (v : E d → E d) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, dist x y = 1 → ⟪x - y, v x - v y⟫ = 0

/-- The velocities `b + Ω x` with `Ω` skew-symmetric. -/
def Trivial (X : Finset (E d)) (v : E d → E d) : Prop :=
  ∃ (b : E d) (W : E d →ₗ[ℝ] E d), (∀ x, ⟪W x, x⟫ = 0) ∧ ∀ x ∈ X, v x = b + W x

/-- All infinitesimal motions of the contact framework are trivial. -/
def Rigid (X : Finset (E d)) : Prop := ∀ v, Motion X v → Trivial X v

theorem Rigid.congruent {X Y : Finset (E d)} (h : Rigid X) (g : Congruent X Y) : Rigid Y := by
  obtain ⟨f,rfl⟩ := g
  intro v hv
  let F := f.toRealAffineIsometryEquiv
  let L := F.linearIsometryEquiv
  have hF : ∀ x y, f x - f y = L (x - y) := by
    intro x y
    have := F.map_vsub x y
    simpa [F,L] using this.symm
  have hm : Motion X fun x => L.symm (v (f x)) := by
    intro x hx y hy hxy
    have := hv _ (mem_image_of_mem f hx) _ (mem_image_of_mem f hy)
      (by rw [f.isometry.dist_eq]; exact hxy)
    rw [hF] at this
    rw [← map_sub, ← L.inner_map_map, L.apply_symm_apply]
    exact this
  obtain ⟨b,W,hW,he⟩ := h _ hm
  refine ⟨L b - L (W (L.symm (f 0))),
    L.toLinearEquiv.toLinearMap ∘ₗ W ∘ₗ L.symm.toLinearEquiv.toLinearMap,?_,?_⟩
  · intro x
    have := hW (L.symm x)
    rw [← L.inner_map_map, L.apply_symm_apply] at this
    simpa using this
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have h1 := congrArg L (he x hx)
    rw [L.apply_symm_apply, map_add] at h1
    have h2 : L.symm (f x) = x + L.symm (f 0) := by
      have := hF x 0
      rw [sub_zero] at this
      rw [← sub_eq_iff_eq_add, ← map_sub, this, L.symm_apply_apply]
    rw [h1]
    simp [h2, map_add]

theorem Motion.sub_trivial {X : Finset (E d)} {v : E d → E d} (hv : Motion X v)
    (b : E d) (W : E d →ₗ[ℝ] E d) (hW : ∀ x, ⟪W x, x⟫ = 0) :
    Motion X fun x => v x - (b + W x) := by
  intro x hx y hy hxy
  have h := hv x hx y hy hxy
  have h2 : v x - (b + W x) - (v y - (b + W y)) = (v x - v y) - W (x - y) := by
    rw [map_sub]; abel
  rw [h2, inner_sub_right, h, real_inner_comm, hW, sub_zero]

theorem root2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)

/-- After subtracting a trivial motion, a motion of the regular cross-polytope vanishes. -/
theorem cross_motion (hd : 3 ≤ d) (v : E d → E d) (hv : Motion (cross d) v) :
    ∃ (b : E d) (W : E d →ₗ[ℝ] E d), (∀ x, ⟪W x, x⟫ = 0) ∧ ∀ x ∈ cross d, v x = b + W x := by
  have r0 : Real.sqrt 2 ≠ 0 := by positivity
  let p := fun i => v (axis i)
  let m := fun i => v (-axis i)
  have key : ∀ i j, i ≠ j →
      (p i i - p j i) = (p i j - p j j) ∧ (p i i - m j i) = -(p i j - m j j) ∧
      -(m i i - p j i) = (m i j - p j j) ∧ (m i i - m j i) = (m i j - m j j) := by
    intro i j hij
    have hm : ∀ (b c : Bool), ⟪vertex (i,b) - vertex (j,c), v (vertex (i,b)) - v (vertex (j,c))⟫ = 0 :=
      fun b c => hv _ (mem_image_of_mem _ (mem_univ _)) _ (mem_image_of_mem _ (mem_univ _))
        ((vertex_contact i j b c).mpr hij.symm)
    have ax : ∀ (x : E d) (k : Fin d), ⟪axis k, x⟫ = x k / Real.sqrt 2 := by
      intro x k
      rw [real_inner_comm, axis_inner]
      ring
    have h1 := hm true true
    have h2 := hm true false
    have h3 := hm false true
    have h4 := hm false false
    simp only [vertex, if_true, Bool.false_eq_true, if_false, inner_sub_left, inner_neg_left, ax,
      PiLp.sub_apply] at h1 h2 h3 h4
    field_simp at h1 h2 h3 h4
    refine ⟨?_,?_,?_,?_⟩ <;> simp only [p,m] <;> linarith
  have third : ∀ i j : Fin d, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j := by
    intro i j _
    have : ({i,j} : Finset (Fin d)).card < (univ : Finset (Fin d)).card := by
      rw [card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt (card_le_two) (by omega)
    obtain ⟨k,_,hk⟩ := exists_mem_notMem_of_card_lt_card this
    simp only [mem_insert, mem_singleton, not_or] at hk
    exact ⟨k,hk⟩
  -- the diagonal parts vanish
  have dsum : ∀ i j, i ≠ j → (p i i - m i i) + (p j j - m j j) = 0 := by
    intro i j hij
    obtain ⟨h1,h2,h3,h4⟩ := key i j hij
    linarith
  have diag : ∀ i, p i i = m i i := by
    intro i
    obtain ⟨j,hj⟩ : ∃ j : Fin d, j ≠ i := by
      have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr (by omega)
      exact exists_ne i
    obtain ⟨k,hk1,hk2⟩ := third i j hj.symm
    have a := dsum i j hj.symm
    have b := dsum i k hk1.symm
    have c := dsum j k hk2.symm
    linarith
  have skew : ∀ i j, i ≠ j → (p i j - m i j) + (p j i - m j i) = 0 := by
    intro i j hij
    obtain ⟨h1,h2,h3,h4⟩ := key i j hij
    linarith
  have mean : ∀ i j, i ≠ j → p j i + m j i = 2 * p i i := by
    intro i j hij
    obtain ⟨h1,h2,h3,h4⟩ := key i j hij
    have := diag i
    have := diag j
    linarith
  let b : E d := WithLp.toLp 2 fun i => p i i
  let W : E d →ₗ[ℝ] E d :=
    { toFun := fun x => ∑ i, (x i * (Real.sqrt 2 / 2)) • (p i - m i)
      map_add' := by
        intro x y
        rw [← sum_add_distrib]
        exact sum_congr rfl fun i _ => by rw [PiLp.add_apply, add_mul, add_smul]
      map_smul' := by
        intro a x
        rw [RingHom.id_apply, smul_sum]
        exact sum_congr rfl fun i _ => by
          rw [PiLp.smul_apply, smul_eq_mul, mul_assoc, mul_smul] }
  have Wj : ∀ x j, W x j = ∑ i, (x i * (Real.sqrt 2 / 2)) * (p i j - m i j) := by
    intro x j
    change (∑ i, (x i * (Real.sqrt 2 / 2)) • (p i - m i) : E d) j = _
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    rfl
  have Wax : ∀ i, W (axis i) = (1/2 : ℝ) • (p i - m i) := by
    intro i
    change (∑ k, (axis i k * (Real.sqrt 2 / 2)) • (p k - m k) : E d) = _
    rw [sum_eq_single i]
    · rw [axis_apply, if_pos rfl]
      congr 1
      field_simp
    · intro k _ hk
      rw [axis_apply, if_neg hk]
      simp
    · simp
  refine ⟨b,W,?_,?_⟩
  · intro x
    have h1 : ⟪W x, x⟫ = ∑ j, ∑ i, (x i * x j * (Real.sqrt 2 / 2)) * (p i j - m i j) := by
      rw [PiLp.inner_apply]
      apply sum_congr rfl
      intro j _
      rw [Wj]
      simp only [RCLike.inner_apply, conj_trivial, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    have h2 : ⟪W x, x⟫ = -⟪W x, x⟫ := by
      conv_lhs => rw [h1, sum_comm]
      rw [h1, ← sum_neg_distrib]
      apply sum_congr rfl
      intro i _
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro j _
      by_cases hij : i = j
      · subst hij
        rw [diag]
        ring
      · linear_combination (x i * x j * (Real.sqrt 2 / 2)) * skew i j hij
    linarith
  · have hb : ∀ i, b = (1/2 : ℝ) • (p i + m i) := by
      intro i
      ext k
      change p k k = (1/2) * (p i k + m i k)
      by_cases hk : k = i
      · subst hk
        linarith [diag k]
      · linarith [mean k i hk]
    intro x hx
    obtain ⟨i,rfl | rfl⟩ := mem_cross.mp hx
    · rw [Wax, hb i]
      change p i = _
      module
    · rw [map_neg, Wax, hb i]
      change m i = _
      module

/-- The two independent contact conditions with a pair of coordinates. -/
theorem axis_contact_inner {q u : E d} {i : Fin d} (h : ⟪q - axis i, u⟫ = 0) :
    u i = Real.sqrt 2 * ⟪q,u⟫ := by
  rw [inner_sub_left, real_inner_comm u (axis i), axis_inner] at h
  have r0 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp at h
  linarith

theorem neg_axis_contact_inner {q u : E d} {i : Fin d} (h : ⟪q - -axis i, u⟫ = 0) :
    u i = -(Real.sqrt 2 * ⟪q,u⟫) := by
  rw [inner_sub_left, inner_neg_left, real_inner_comm u (axis i), axis_inner] at h
  have r0 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp at h
  linarith

/-- A cap over a fixed facet is fixed. -/
theorem cap_fixed (hd : 1 ≤ d) (s : Finset (Fin d)) (u : E d)
    (h : ∀ y ∈ cross d, dist (cap s) y = 1 → ⟪cap s - y, u⟫ = 0) : u = 0 := by
  set l := ⟪cap s,u⟫ with hl
  have hr := root_gt_one hd
  have hq := root_sq d
  have r0 : Real.sqrt 2 ≠ 0 := by positivity
  have hu : ∀ i, u i = (if i ∈ s then (-1 : ℝ) else 1) * (Real.sqrt 2 * l) := by
    intro i
    obtain ⟨hp,hm⟩ := cap_axis hd s i
    by_cases his : i ∈ s
    · rw [if_pos his] at hm ⊢
      rw [neg_axis_contact_inner (h _ (mem_cross.mpr ⟨i,Or.inr rfl⟩) ((contact_sq _ _).mpr hm))]
      ring
    · rw [if_neg his] at hp ⊢
      rw [axis_contact_inner (h _ (mem_cross.mpr ⟨i,Or.inl rfl⟩) ((contact_sq _ _).mpr hp))]
      ring
  have hc : l = d * (l / (capRoot d - 1)) := by
    conv_lhs => rw [hl, PiLp.inner_apply]
    have : ∀ i ∈ (univ : Finset (Fin d)), ⟪cap s i, u i⟫ = l / (capRoot d - 1) := by
      intro i _
      rw [hu, cap_apply]
      simp only [RCLike.inner_apply, conj_trivial]
      have : capRoot d - 1 ≠ 0 := by linarith
      split <;> field_simp
    rw [sum_congr rfl this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hl0 : l = 0 := by
    have h1 : capRoot d - 1 ≠ 0 := by linarith
    field_simp at hc
    have : l * capRoot d * (capRoot d - 1) = 0 := by linear_combination l * hq - hc
    rcases mul_eq_zero.mp this with h2 | h2
    · rcases mul_eq_zero.mp h2 with h3 | h3
      · exact h3
      · linarith
    · exact absurd h2 h1
  ext i
  rw [hu, hl0]
  simp

/-- A companion of one fixed cap is fixed. -/
theorem hybrid_fixed (hd : 2 ≤ d) {k : ℕ}
    (hk : threshold d - 1 < k ∧ (k : ℝ) < threshold d) (e : Fin d) (s : Finset (Fin d))
    (he : e ∉ s) (hs : s.card = k) (u : E d)
    (h : ∀ y ∈ cross d, dist (hybrid e k) y = 1 → ⟪hybrid e k - y, u⟫ = 0)
    (hc : ⟪hybrid e k - cap s, u⟫ = 0) : u = 0 := by
  have hd1 : 1 ≤ d := by omega
  subst hs
  set l := ⟪hybrid e s.card,u⟫ with hl
  have hr := root_gt_one hd1
  have r2 := root2_sq
  have r0 : Real.sqrt 2 ≠ 0 := by positivity
  have hu : ∀ i, i ≠ e → u i = Real.sqrt 2 * l := by
    intro i hi
    exact axis_contact_inner (h _ (mem_cross.mpr ⟨i,Or.inl rfl⟩)
      ((hybrid_incidence hd hk e i).2.2.mpr hi))
  set H := hybridU d s.card with hH
  set t := hybridT d s.card with ht
  set c := capUnit d with hcu
  have hcpos : c ≠ 0 := by
    rw [hcu, capUnit]
    have : capRoot d - 1 ≠ 0 := by linarith
    positivity
  set U := u e / Real.sqrt 2 with hU
  have hue : u e = Real.sqrt 2 * U := by rw [hU]; field_simp
  -- first the inner product with the companion itself
  have h1 : l = ((d : ℝ) - 1) * (t * l) + H * U := by
    have : ⟪hybrid e s.card,u⟫ = ∑ i, (t * l + if i = e then H * U - t * l else 0) := by
      rw [PiLp.inner_apply]
      apply sum_congr rfl
      intro i _
      simp only [RCLike.inner_apply, conj_trivial, hybrid, site_apply, hybridVector]
      by_cases hi : i = e
      · subst hi
        rw [if_pos rfl, if_pos rfl, hue]
        field_simp
        ring
      · rw [if_neg hi, if_neg hi, hu i hi]
        field_simp
        ring
    rw [sum_add_distrib, sum_ite_eq' univ e] at this
    refine hl.trans (this.trans ?_)
    simp
    ring
  -- the same for the cap
  have h2 : l = c * (((d : ℝ) - 1 - 2 * s.card) * l + U) := by
    have hcl : ⟪cap s,u⟫ = l := by
      rw [inner_sub_left] at hc
      linarith
    have : ⟪cap s,u⟫ = ∑ i, (c * l + (if i = e then c * U - c * l else 0)
        + if i ∈ s then -2 * (c * l) else 0) := by
      rw [PiLp.inner_apply]
      apply sum_congr rfl
      intro i _
      simp only [RCLike.inner_apply, conj_trivial, cap, site_apply, capVector]
      by_cases hi : i = e
      · subst hi
        rw [if_pos rfl, if_neg he, if_neg he, hue]
        field_simp
        ring
      · rw [if_neg hi, hu i hi]
        split <;> field_simp <;> ring
    rw [sum_add_distrib, sum_add_distrib, sum_ite_eq' univ e, sum_ite_mem, univ_inter] at this
    refine hcl.symm.trans (this.trans ?_)
    simp
    ring
  have h3 := hybrid_norm hd e s.card
  have h4 := hybrid_cap_dot hd1 e s he
  have h5 : ∑ i, hybridVector e s.card i ^ 2 = ((d : ℝ) - 1) * t^2 + H^2 := by
    have : ∀ i ∈ (univ : Finset (Fin d)), hybridVector e s.card i ^ 2 =
        t^2 + if i = e then H^2 - t^2 else 0 := by
      intro i _
      rw [hybridVector]
      split <;> ring
    rw [sum_congr rfl this, sum_add_distrib, sum_ite_eq' univ e]
    simp
    ring
  have h6 : ∑ i, hybridVector e s.card i * capVector s i =
      c * (((d : ℝ) - 1 - 2 * s.card) * t + H) := by
    have : ∀ i ∈ (univ : Finset (Fin d)), hybridVector e s.card i * capVector s i =
        c * t + (if i = e then c * H - c * t else 0) + if i ∈ s then -2 * (c * t) else 0 := by
      intro i _
      rw [hybridVector, capVector]
      by_cases hi : i = e
      · subst hi
        rw [if_pos rfl, if_neg he, if_neg he]
        simp
        ring
      · rw [if_neg hi, if_neg hi]
        split <;> ring
    rw [sum_congr rfl this, sum_add_distrib, sum_add_distrib, sum_ite_eq' univ e, sum_ite_mem,
      univ_inter]
    simp
    ring
  rw [h5] at h3
  rw [h6] at h4
  have hne : H ≠ 1 + t := by
    intro hbad
    have h7 := (hybrid_axis hd e s.card e).1
    rw [hybridVector, if_pos rfl, ← hH, ← ht, hbad] at h7
    have h8 := (hybrid_incidence hd hk e e).1
    rw [sep_sq, h7] at h8
    norm_num at h8
  -- eliminate the last coordinate
  have hl0 : l * (H - (1 + t)) = 0 := by
    set K := ((d : ℝ) - 1 - 2 * s.card)
    have e1 : c * (K * t + H) = t + c := h4
    have e2 : l = c * (K * l + U) := h2
    have e4 : l * (1 - ((d:ℝ)-1) * t) = H * U := by linarith
    have e5 : c * (U * t - l * (H - 1)) = 0 := by linear_combination -l * e1 - t * e2
    have e6 : U * t = l * (H - 1) := by
      have := (mul_eq_zero.mp e5).resolve_left hcpos
      linarith
    have e7 : l * (H * (H - 1)) = l * (t - ((d:ℝ)-1) * t^2) := by
      linear_combination -H * e6 - t * e4
    linear_combination l * h3 - e7
  have hl1 : l = 0 := (mul_eq_zero.mp hl0).resolve_right (sub_ne_zero.mpr hne)
  have hU0 : U = 0 := by
    rw [hl1] at h2
    have : c * U = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hcpos
  ext i
  by_cases hi : i = e
  · subst hi
    rw [hue, hU0]
    simp
  · rw [hu i hi, hl1]
    simp

/-- The linear map with a given skew-symmetric matrix. -/
def skewMap (w : Fin d → Fin d → ℝ) : E d →ₗ[ℝ] E d :=
  { toFun := fun x => WithLp.toLp 2 fun k => ∑ l, w k l * x l
    map_add' := by
      intro x y
      ext k
      simp [mul_add, sum_add_distrib]
    map_smul' := by
      intro a x
      ext k
      simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
      exact sum_congr rfl fun i _ => by ring }

theorem skewMap_apply (w : Fin d → Fin d → ℝ) (x : E d) (k : Fin d) :
    skewMap w x k = ∑ l, w k l * x l := rfl

theorem skewMap_skew (w : Fin d → Fin d → ℝ) (hw : ∀ k l, w k l = -w l k) (x : E d) :
    ⟪skewMap w x, x⟫ = 0 := by
  have h1 : ⟪skewMap w x, x⟫ = ∑ k, ∑ l, x k * (w k l * x l) := by
    rw [PiLp.inner_apply]
    apply sum_congr rfl
    intro k _
    rw [skewMap_apply]
    simp only [RCLike.inner_apply, conj_trivial, mul_sum]
  have h2 : ⟪skewMap w x, x⟫ = -⟪skewMap w x, x⟫ := by
    conv_lhs => rw [h1, sum_comm]
    rw [h1, ← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    rw [hw j i]
    ring
  linarith

#print axioms cross_motion
#print axioms cap_fixed
#print axioms hybrid_fixed

end ContactProofs.PaperA
