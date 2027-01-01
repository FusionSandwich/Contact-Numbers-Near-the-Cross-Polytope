/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.SharpLinear
import ContactProofs.PaperA.PointStrain

/-! # The companion forces displacement of order `d^{3/2} δ` -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d n f : ℕ} {X : Finset (E d)}

set_option maxHeartbeats 2000000 in
theorem companion_sharp (hd : 1000 ≤ d) {e : Fin d} {s t : Finset (Fin d)} (hes : e ∉ s) (het : e ∉ t)
    (hst : s.card = t.card) (hk : threshold d - 1 < s.card ∧ (s.card:ℝ) < threshold d)
    (b1 : (d:ℝ)/5 ≤ (s \ t).card) (b2 : (d:ℝ)/5 ≤ (t \ s).card) (b3 : (d:ℝ)/5 ≤ (s ∩ t).card)
    (b4 : (d:ℝ)/5 ≤ (univ \ insert e (s ∪ t)).card)
    (hc : cross d ⊆ X) (hx : hybrid e s.card ∈ X)
    (hXs : X ⊆ insert (hybrid e s.card) (cross d ∪ {cap s, cap t}))
    (hn : X.card = n+1) (hX : Separated X) (hf : contacts X = f) (hr : Rigid X)
    {C : ℝ} (h : WorksWith C 1 d (n+1) f) : d * Real.sqrt d ≤ 36000 * C := by
  have hdR : (1000:ℝ) ≤ d := by exact_mod_cast hd
  have hd2 : 2 ≤ d := by omega
  obtain ⟨μ,ω,h1,h2,h3,h4⟩ := companion_numbers hd hk
  obtain ⟨hT,hU⟩ := hybrid_interior hd2 hk
  have he := hybrid_equation hd2 s.card
  have r0 : (0:ℝ) < Real.sqrt 2 := by positivity
  have r2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  set x := hybrid e s.card with hxd
  set T := hybridT d s.card with hTd
  set U := hybridU d s.card with hUd
  set c := capUnit d with hcd
  set N : ℝ := d/5 with hN
  have hN0 : 0 < N := by rw [hN]; linarith
  let a : E d := avgVec (s \ t) + avgVec (t \ s)
  let b : E d := avgVec (univ \ insert e (s ∪ t)) - avgVec (s ∩ t)
  let m : E d := WithLp.toLp 2 fun i => if i = e then (1:ℝ) else μ
  have pos : ∀ {S : Finset (Fin d)}, N ≤ S.card → 0 < S.card := fun hS => by
    exact_mod_cast hN0.trans_le hS
  have inv : ∀ {S : Finset (Fin d)}, N ≤ S.card → |((S.card:ℝ))⁻¹| ≤ 1/N := fun hS => by
    rw [abs_of_nonneg (by positivity), ← one_div]
    exact one_div_le_one_div_of_le hN0 hS
  have hN1 : 0 ≤ 1/N := by positivity
  have hae : ∀ i, a i = (if i ∈ s \ t then ((s \ t).card:ℝ)⁻¹ else 0) +
      if i ∈ t \ s then ((t \ s).card:ℝ)⁻¹ else 0 := fun i => rfl
  have hbe : ∀ i, b i = (if i ∈ univ \ insert e (s ∪ t) then ((univ \ insert e (s ∪ t)).card:ℝ)⁻¹ else 0) -
      if i ∈ s ∩ t then ((s ∩ t).card:ℝ)⁻¹ else 0 := fun i => rfl
  have ha : ∀ i, |a i| ≤ 1/N := fun i => by
    rw [hae]
    by_cases i1 : i ∈ s <;> by_cases i2 : i ∈ t <;> simp only [mem_sdiff, i1, i2, not_true_eq_false,
      not_false_eq_true, and_true, and_false, if_true, if_false, add_zero, zero_add, abs_zero]
    · exact hN1
    · exact inv b1
    · exact inv b2
    · exact hN1
  have hb : ∀ i, |b i| ≤ 1/N := fun i => by
    rw [hbe]
    by_cases i1 : i ∈ s ∩ t
    · have i2 : i ∉ univ \ insert e (s ∪ t) := fun h => (mem_sdiff.mp h).2
        (mem_insert_of_mem (mem_union_left _ (mem_inter.mp i1).1))
      rw [if_neg i2, if_pos i1, zero_sub, abs_neg]; exact inv b3
    · rw [if_neg i1, sub_zero]
      split_ifs
      · exact inv b4
      · rw [abs_zero]; exact hN1
  have hab : ∀ i, a i * b i = 0 := fun i => by
    rw [hae, hbe]
    by_cases i1 : i ∈ s <;> by_cases i2 : i ∈ t <;> simp [i1, i2]
  -- scalar products
  have xo : ∀ i, i ≠ e → x i = T / Real.sqrt 2 := fun i hi => by rw [hxd, hybrid_apply, if_neg hi]
  have xe : x e = U / Real.sqrt 2 := by rw [hxd, hybrid_apply, if_pos rfl]
  have ne1 : ∀ {i}, i ∈ s → i ≠ e := fun hi h => hes (h ▸ hi)
  have ne2 : ∀ {i}, i ∈ t → i ≠ e := fun hi h => het (h ▸ hi)
  have out : ∀ {i}, i ∈ univ \ insert e (s ∪ t) → i ≠ e ∧ i ∉ s ∧ i ∉ t := fun hi => by
    simpa [not_or] using hi
  have ax : ⟪a, x⟫ = 2*T / Real.sqrt 2 := by
    rw [inner_add_left, avgVec_inner (pos b1) fun i hi => xo i (ne1 (mem_sdiff.mp hi).1),
      avgVec_inner (pos b2) fun i hi => xo i (ne2 (mem_sdiff.mp hi).1)]; ring
  have bx : ⟪b, x⟫ = 0 := by
    rw [inner_sub_left, avgVec_inner (pos b4) fun i hi => xo i (out hi).1,
      avgVec_inner (pos b3) fun i hi => xo i (ne1 (mem_inter.mp hi).1), sub_self]
  have as : ⟪a, cap s⟫ = 0 := by
    rw [inner_add_left, avgVec_inner (c := -c / Real.sqrt 2) (pos b1) fun i hi => by
        rw [cap_coord, if_pos (mem_sdiff.mp hi).1],
      avgVec_inner (c := c / Real.sqrt 2) (pos b2) fun i hi => by
        rw [cap_coord, if_neg (mem_sdiff.mp hi).2]]; ring
  have at' : ⟪a, cap t⟫ = 0 := by
    rw [inner_add_left, avgVec_inner (c := c / Real.sqrt 2) (pos b1) fun i hi => by
        rw [cap_coord, if_neg (mem_sdiff.mp hi).2],
      avgVec_inner (c := -c / Real.sqrt 2) (pos b2) fun i hi => by
        rw [cap_coord, if_pos (mem_sdiff.mp hi).1]]; ring
  have bs : ⟪b, cap s⟫ = 2*c / Real.sqrt 2 := by
    rw [inner_sub_left, avgVec_inner (c := c / Real.sqrt 2) (pos b4) fun i hi => by
        rw [cap_coord, if_neg (out hi).2.1],
      avgVec_inner (c := -c / Real.sqrt 2) (pos b3) fun i hi => by
        rw [cap_coord, if_pos (mem_inter.mp hi).1]]; ring
  have bt : ⟪b, cap t⟫ = 2*c / Real.sqrt 2 := by
    rw [inner_sub_left, avgVec_inner (c := c / Real.sqrt 2) (pos b4) fun i hi => by
        rw [cap_coord, if_neg (out hi).2.2],
      avgVec_inner (c := -c / Real.sqrt 2) (pos b3) fun i hi => by
        rw [cap_coord, if_pos (mem_inter.mp hi).2]]; ring
  have xm : ⟪x, m⟫ = μ / Real.sqrt 2 := by
    rw [normal_inner, hxd, hybrid_total, ← hxd, xe, ← hTd, ← hUd]
    linear_combination h2 / Real.sqrt 2
  have pm : ∀ i, ⟪axis i, m⟫ = (if i = e then 1 else μ) / Real.sqrt 2 := fun i => by
    rw [real_inner_comm, axis, EuclideanSpace.inner_single_right]
    simp [m, div_eq_mul_inv, mul_comm]
  have qm : ∀ r : Finset (Fin d), e ∉ r → r.card = s.card →
      ⟪cap r, m⟫ = c*(μ*(d-2*s.card) + 1 - μ) / Real.sqrt 2 := fun r hr' hrc => by
    rw [normal_inner, cap_total, cap_coord, if_neg hr', hrc, ← hcd]; ring
  -- places of the points
  have hxc : x ∉ cross d := fun h => by
    have := hybrid_separated hd2 hk e _ h
    rw [dist_self] at this; norm_num at this
  have hcc : ∀ r : Finset (Fin d), cap r ∉ cross d := fun r h => by
    have := cap_separated (by omega : 1 ≤ d) r _ h
    rw [dist_self] at this; norm_num at this
  have hcx : ∀ r : Finset (Fin d), e ∉ r → cap r ≠ x := fun r hr' h => by
    have h5 := capPole_contact (by omega : 1 ≤ d) r e
    rw [capPole, vertex, h] at h5
    simp only [hr', not_false_eq_true, decide_true, if_true] at h5
    exact ((hybrid_incidence hd2 hk e e).2.2.mp h5) rfl
  let v := twist ω a b x m
  have hω0 := abs_nonneg ω
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by linarith)
  have hsd2 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) d)
  set κ : ℝ := 2*Real.sqrt d/N^2 with hκ
  have hκ0 : 0 < κ := by positivity
  -- residual of a cap and the companion
  have capx : ∀ r : Finset (Fin d), e ∉ r → r.card = s.card → ⟪a, cap r⟫ = 0 →
      ⟪b, cap r⟫ = 2*c / Real.sqrt 2 → ⟪x - cap r, v x - v (cap r)⟫ = 0 := by
    intro r hr' hrc g1 g2
    rw [twist_additions hxc (hcc r), if_pos rfl, if_neg (hcx r hr'), sub_zero, inner_sub_left, xm,
      qm r hr' hrc, ax, bx, g1, g2]
    have : 2*ω*(2*T/Real.sqrt 2 - 0)*(0 - 2*c/Real.sqrt 2) = -(4*ω*T*c) := by
      rw [show 2*ω*(2*T/Real.sqrt 2 - 0)*(0 - 2*c/Real.sqrt 2) = -(8*ω*T*c/(Real.sqrt 2*Real.sqrt 2)) by
        field_simp; ring, r2]; ring
    rw [this]
    linear_combination h3
  have capcap : ∀ r r' : Finset (Fin d), e ∉ r → e ∉ r' → ⟪a, cap r⟫ = 0 → ⟪a, cap r'⟫ = 0 →
      ⟪cap r - cap r', v (cap r) - v (cap r')⟫ = 0 := by
    intro r r' g1 g2 g3 g4
    rw [twist_additions (hcc r) (hcc r'), if_neg (hcx r g1), if_neg (hcx r' g2), g3, g4]
    simp
  have xpole : ∀ z ∈ cross d, dist x z = 1 → ⟪x - z, v x - v z⟫ = 0 := by
    intro z hz hxz
    rw [twist_mixed hab hxc (by rw [bx, mul_zero]) hz, if_pos rfl]
    obtain ⟨i,rfl | rfl⟩ := mem_cross.mp hz
    · have hi := ((hybrid_incidence hd2 hk e i).2.2).mp hxz
      rw [inner_sub_left, xm, pm, if_neg hi, sub_self]
    · exact absurd hxz (hybrid_incidence hd2 hk e i).2.1.ne'
  have cpole : ∀ r : Finset (Fin d), e ∉ r → ⟪a, cap r⟫ = 0 → ∀ z ∈ cross d,
      ⟪cap r - z, v (cap r) - v z⟫ = 0 := by
    intro r g1 g2 z hz
    rw [twist_mixed hab (hcc r) (by rw [g2, zero_mul]) hz, if_neg (hcx r g1), inner_zero_right]
  have swap : ∀ y z : E d, ⟪y - z, v y - v z⟫ = ⟪z - y, v z - v y⟫ := fun y z => by
    rw [← neg_sub z y, ← neg_sub (v z) (v y), inner_neg_neg]
  have ht' : t.card = s.card := hst.symm
  have key : ∀ y ∈ X, ∀ z ∈ X, dist y z = 1 → |⟪y - z, v y - v z⟫| ≤ κ := by
    have zero : ∀ {q : ℝ}, q = 0 → |q| ≤ κ := fun h => by rw [h, abs_zero]; exact hκ0.le
    intro y hy z hz hyz
    have cases : ∀ {y}, y ∈ X → y ∈ cross d ∨ y = x ∨ ∃ r : Finset (Fin d), y = cap r ∧ e ∉ r ∧
        r.card = s.card ∧ ⟪a, cap r⟫ = 0 ∧ ⟪b, cap r⟫ = 2*c / Real.sqrt 2 := by
      intro y hy
      rcases mem_insert.mp (hXs hy) with h | h
      · exact Or.inr (Or.inl h)
      rcases mem_union.mp h with h | h
      · exact Or.inl h
      rcases mem_insert.mp h with h | h
      · exact Or.inr (Or.inr ⟨s,h,hes,rfl,as,bs⟩)
      · exact Or.inr (Or.inr ⟨t,mem_singleton.mp h,het,ht',at',bt⟩)
    rcases cases hy with hy' | rfl | ⟨r,rfl,i1,i2,i3,i4⟩ <;>
    rcases cases hz with hz' | rfl | ⟨r',rfl,j1,j2,j3,j4⟩
    · refine (twist_poles hN0 hab ha hb hy' hz').trans ?_
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    · rw [swap]; exact zero (xpole y hy' (by rw [dist_comm]; exact hyz))
    · rw [swap]; exact zero (cpole r' j1 j3 y hy')
    · exact zero (xpole z hz' hyz)
    · rw [sub_self, inner_zero_left]; exact zero rfl
    · exact zero (capx r' j1 j2 j3 j4)
    · exact zero (cpole r i1 i3 z hz')
    · rw [swap]; exact zero (capx r i1 i2 i3 i4)
    · exact zero (capcap r r' i1 j1 i3 j3)
  have hκv : κ = 50*Real.sqrt d/d^2 := by rw [hκ, hN]; field_simp; norm_num
  have hds : 31*(d:ℝ) ≤ d*Real.sqrt d := by
    have : 31 ≤ Real.sqrt d := Real.le_sqrt_of_sq_le (by linarith)
    nlinarith
  have hκd : κ*(d*Real.sqrt d) = 50 := by
    rw [hκv]
    have : Real.sqrt d*Real.sqrt d = d := Real.mul_self_sqrt (by linarith)
    rw [show 50*Real.sqrt d/d^2*(d*Real.sqrt d) = 50*(Real.sqrt d*Real.sqrt d)*d/d^2 by ring, this]
    field_simp
  have haxis : axis e ∈ cross d := mem_cross.mpr ⟨e,Or.inl rfl⟩
  have hfin := set_constant (v := v) hn hX hf hr hκ0 (M := 1/3) (by nlinarith) key hx (hc haxis) ?_ ?_ h
  · have h5 := mul_le_mul_of_nonneg_right hfin (show 0 ≤ d*Real.sqrt d by positivity)
    rw [show 240*(C*κ)*(d*Real.sqrt d) = 240*C*(κ*(d*Real.sqrt d)) by ring, hκd] at h5
    linarith
  · rw [(hybrid_axis hd2 e s.card e).1, hybridVector, if_pos rfl, ← hTd, ← hUd]
    have hT1 : T ≤ 1 := by
      by_contra! h
      nlinarith [sq_nonneg U]
    have := (abs_lt.mp hU).1
    linarith
  · rw [twist_mixed hab hxc (by rw [bx, mul_zero]) haxis, if_pos rfl, inner_sub_left, xm, pm, if_pos rfl,
      ← sub_div, abs_div, abs_of_pos r0, le_div_iff₀ r0]
    have h5 : Real.sqrt 2 ≤ 3/2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h6 := (abs_le.mp h1).2
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith

#print axioms companion_sharp

end ContactProofs.PaperA
