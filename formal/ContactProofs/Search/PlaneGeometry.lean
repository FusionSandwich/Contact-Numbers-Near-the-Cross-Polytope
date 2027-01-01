/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Plane
import ContactProofs.PaperA.FourRank

/-! # No point set has the graph of points and lines

If the noncontact graph consists of points and lines, one affine dependency supported on the
points and one line determines the number of points: it is `(s+w)²` with `w² = s-1`, where `s`
is the number of points on the line. -/

open Classical Matrix Finset
noncomputable section
namespace ContactProofs.Search
open PaperA
local instance (priority := 5000) eqFin9 (n : ℕ) : DecidableEq (Fin n) :=
  fun a b => Classical.propDecidable (a = b)

variable {n r d σ : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} {G : SimpleGraph (Fin n)} {U : Finset (Fin n)}

theorem sum_support (U : Finset (Fin n)) {l l' : Fin n} (hl : l ∉ U) (hl' : l' ∉ U) (hne : l ≠ l')
    {f : Fin n → ℝ} (h : ∀ i, i ∉ insert l (insert l' U) → f i = 0) :
    ∑ i, f i = f l + (f l' + ∑ p ∈ U, f p) := by
  rw [← sum_subset (subset_univ (insert l (insert l' U))) fun i _ hi => h i hi,
    sum_insert (by simp [hne,hl]),sum_insert hl']

/-- The equations at the points and at a line. -/
theorem rows_pair (hs : ∀ i j, T i j = T j i) (h1 : ∀ i, T i i = 1)
    (hU : ∀ p ∈ U, ∀ q ∈ U, p ≠ q → T p q = 0) {l l' : Fin n} (hl : l ∉ U) (hl' : l' ∉ U)
    (hne : l ≠ l') {u : Fin n → ℝ} {c : ℝ} (hu : ∀ i, i ∉ insert l (insert l' U) → u i = 0)
    (hc : ∀ i, (T *ᵥ u) i = c) :
    (∀ p ∈ U, u p = c - T l p * u l - T l' p * u l') ∧
    (1 - ∑ p ∈ U, T l p ^ 2) * u l + (T l l' - ∑ p ∈ U, T l p * T l' p) * u l' =
      c * (1 - ∑ p ∈ U, T l p) := by
  have key (i : Fin n) : T i l * u l + (T i l' * u l' + ∑ p ∈ U, T i p * u p) = c := by
    rw [← hc i,mulVec,dotProduct]
    exact (sum_support U hl hl' hne fun j hj => by rw [hu j hj,mul_zero]).symm
  have h2 : ∀ p ∈ U, u p = c - T l p * u l - T l' p * u l' := by
    intro p hp
    have := key p
    rw [sum_eq_single p (fun q hq hqp => by rw [hU p hp q hq hqp.symm,zero_mul])
      (fun h => absurd hp h),h1,hs p l,hs p l'] at this
    linarith
  refine ⟨h2,?_⟩
  have h3 := key l
  rw [h1,sum_congr rfl fun p hp => by rw [h2 p hp]] at h3
  have h4 : ∑ p ∈ U, T l p * (c - T l p * u l - T l' p * u l') = c * ∑ p ∈ U, T l p -
      (∑ p ∈ U, T l p ^ 2) * u l - (∑ p ∈ U, T l p * T l' p) * u l' := by
    rw [mul_sum,sum_mul,sum_mul,← sum_sub_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun p _ => by ring
  rw [h4] at h3
  linarith

variable (hr : 3 ≤ r) (h : Level r T) (h1 : ∀ i, T i i = 1)
  (hG : ∀ i j, G.Adj i j ↔ i ≠ j ∧ T i j ≠ 0) (hP : Plane G U σ)
include h h1 hG hP

theorem zero_of {i j : Fin n} (hij : i ≠ j) (ha : ¬ G.Adj i j) : T i j = 0 := by
  by_contra hc; exact ha ((hG i j).mpr ⟨hij,hc⟩)

include hr in
/-- The Schur complement at two lines. -/
theorem schur (hn : n + 1 ≤ U.card + 2 + r) {l l' : Fin n} (hl : l ∉ U) (hl' : l' ∉ U)
    (hne : l ≠ l') : 1 - ∑ p ∈ U, T l p ^ 2 < 0 ∧
      (1 - ∑ p ∈ U, T l p ^ 2) * (1 - ∑ p ∈ U, T l' p ^ 2) =
        (T l l' - ∑ p ∈ U, T l p * T l' p) ^ 2 := by
  have hU : ∀ p ∈ U, ∀ q ∈ U, p ≠ q → T p q = 0 := fun p hp q hq hpq =>
    zero_of h h1 hG hP hpq (hP.indep p hp q hq)
  have hZ : (insert l (insert l' U)).card = U.card + 2 := by
    rw [card_insert_of_notMem (by simp [hne,hl]),card_insert_of_notMem hl']
  obtain ⟨u,h0,hT,hu⟩ := h.kernel_in (insert l (insert l' U)) (by rw [Fintype.card_fin,hZ]; omega)
  have hc : ∀ i, (T *ᵥ u) i = 0 := fun i => congrFun hT i
  obtain ⟨a1,a2⟩ := rows_pair h.symm h1 hU hl hl' hne hu hc
  obtain ⟨_,a3⟩ := rows_pair h.symm h1 hU hl' hl hne.symm (fun i hi => hu i (by
    rwa [Finset.insert_comm] at hi)) hc
  have hol (p) (hp : p ∈ U) : T l p ≤ 0 := h.off _ _ fun e => hl (e ▸ hp)
  have hol' (p) (hp : p ∈ U) : T l' p ≤ 0 := h.off _ _ fun e => hl' (e ▸ hp)
  have hpos : ∀ p ∈ U, 0 ≤ T l p * T l' p := fun p hp => mul_nonneg_of_nonpos_of_nonpos (hol p hp) (hol' p hp)
  have hneg : T l l' - ∑ p ∈ U, T l p * T l' p < 0 := by
    have hs := sum_nonneg hpos
    have ht := h.off l l' hne
    rcases hP.cover l l' hl hl' hne with ha | ⟨p,hp,ha,hb⟩
    · have := lt_of_le_of_ne ht ((hG l l').mp ha).2
      linarith
    · have h3 : 0 < T l p * T l' p := mul_pos_of_neg_of_neg
        (lt_of_le_of_ne (hol p hp) ((hG _ _).mp ha).2) (lt_of_le_of_ne (hol' p hp) ((hG _ _).mp hb).2)
      have := h3.trans_le (single_le_sum hpos hp)
      linarith
  rw [h.symm l' l,sum_congr rfl fun p _ => mul_comm (T l' p) (T l p)] at a3
  set S := T l l' - ∑ p ∈ U, T l p * T l' p
  set A := 1 - ∑ p ∈ U, T l p ^ 2
  set B := 1 - ∑ p ∈ U, T l' p ^ 2
  have hx : u l ≠ 0 ∨ u l' ≠ 0 := by
    by_contra! hc'
    apply h0
    funext i
    by_cases hi : i ∈ insert l (insert l' U)
    · rcases mem_insert.mp hi with rfl | hi
      · exact hc'.1
      · rcases mem_insert.mp hi with rfl | hi
        · exact hc'.2
        · rw [a1 i hi,hc'.1,hc'.2]; simp
    · exact hu i hi
  have hAB : A * B = S^2 := by
    have e1 : (A*B-S^2) * u l = 0 := by linear_combination B * a2 - S * a3
    have e2 : (A*B-S^2) * u l' = 0 := by linear_combination A * a3 - S * a2
    rcases hx with hx | hx
    · linarith [(mul_eq_zero.mp e1).resolve_right hx]
    · linarith [(mul_eq_zero.mp e2).resolve_right hx]
  refine ⟨?_,hAB⟩
  by_contra! hA
  have hS2 : 0 < S^2 := by nlinarith
  have hA0 : 0 < A := lt_of_le_of_ne hA fun e => by rw [← e,zero_mul] at hAB; linarith
  -- a nonnegative kernel vector
  have hxy : 0 ≤ u l * u l' := by
    have : A * (u l * u l') = -S * u l'^2 := by linear_combination u l' * a2
    have h5 : 0 ≤ -S * u l'^2 := mul_nonneg (by linarith) (sq_nonneg _)
    rw [← this] at h5
    exact nonneg_of_mul_nonneg_right h5 hA0
  have final : ∀ y : Fin n → ℝ, y ≠ 0 → (∀ i, (T *ᵥ y) i = 0) → (∀ i, 0 ≤ y i) → False := by
    intro y hy hTy hy0
    have h6 := h.sphere y hy0 hy fun i _ => hTy i
    rw [filter_eq_empty_iff.mpr fun i _ => not_not.mpr (hTy i),card_empty] at h6
    omega
  have sgn (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (p) (hp : p ∈ U) : 0 ≤ 0 - T l p * a - T l' p * b := by
    have := mul_nonneg (neg_nonneg.mpr (hol p hp)) ha
    have := mul_nonneg (neg_nonneg.mpr (hol' p hp)) hb
    linarith
  have hcases : (0 ≤ u l ∧ 0 ≤ u l') ∨ (0 ≤ -u l ∧ 0 ≤ -u l') := by
    rcases mul_nonneg_iff.mp hxy with hh | hh
    · exact Or.inl hh
    · exact Or.inr ⟨by linarith [hh.1],by linarith [hh.2]⟩
  rcases hcases with ⟨b1,b2⟩ | ⟨b1,b2⟩
  · refine final u h0 hc fun i => ?_
    by_cases hi : i ∈ insert l (insert l' U)
    · rcases mem_insert.mp hi with rfl | hi
      · exact b1
      · rcases mem_insert.mp hi with rfl | hi
        · exact b2
        · rw [a1 i hi]; exact sgn _ _ b1 b2 i hi
    · exact (hu i hi).ge
  · refine final (-u) (neg_ne_zero.mpr h0) (fun i => by rw [mulVec_neg,Pi.neg_apply,hc i,neg_zero]) fun i => ?_
    rw [Pi.neg_apply]
    by_cases hi : i ∈ insert l (insert l' U)
    · rcases mem_insert.mp hi with rfl | hi
      · exact b1
      · rcases mem_insert.mp hi with rfl | hi
        · exact b2
        · rw [a1 i hi]
          have := sgn _ _ b1 b2 i hi
          linarith
    · rw [hu i hi,neg_zero]

include hr in
/-- All entries of a line are equal, and they are determined by the number of its points. -/
theorem line_entries (hn : n + 1 ≤ U.card + 2 + r) {l : Fin n} (hl : l ∉ U)
    (hU : ∃ p ∈ U, G.Adj l p) : ∃ g : ℝ, 0 < g ∧ (∀ p ∈ U, G.Adj l p → T l p = -g) ∧
      (((U.filter fun p => G.Adj l p).card:ℝ) - 1) * g^2 = 1 ∧ 1 - ∑ p ∈ U, T l p ^ 2 = -g^2 := by
  have key : ∀ p ∈ U, G.Adj l p → T l p ^ 2 = -(1 - ∑ p ∈ U, T l p ^ 2) := by
    intro p hp ha
    have h3 := hP.three p hp l ha.symm
    have h4 : 1 < ((nbr G p).erase l).card := by
      rw [card_erase_of_mem (mem_nbr.mpr ha.symm)]
      change 1 < dg G p - 1
      omega
    obtain ⟨a,ha1,b,hb1,hab⟩ := one_lt_card.mp h4
    obtain ⟨ha2,ha3⟩ := mem_erase.mp ha1
    obtain ⟨hb2,hb3⟩ := mem_erase.mp hb1
    rw [mem_nbr] at ha3 hb3
    have two {x y : Fin n} (hx : G.Adj p x) (hy : G.Adj p y) (hxy : x ≠ y) :
        1 - ∑ p ∈ U, T x p ^ 2 < 0 ∧ T x p ≠ 0 ∧
        (1 - ∑ p ∈ U, T x p ^ 2) * (1 - ∑ p ∈ U, T y p ^ 2) = (T x p * T y p)^2 := by
      obtain ⟨c1,c2⟩ := hP.meet p hp x y hx hy hxy
      obtain ⟨c3,c4⟩ := schur hr h h1 hG hP hn (fun hh => hP.indep p hp x hh hx)
        (fun hh => hP.indep p hp y hh hy) hxy
      refine ⟨c3,((hG _ _).mp hx.symm).2,?_⟩
      rw [c4,zero_of h h1 hG hP hxy c1,sum_eq_single p]
      · ring
      · intro q hq hqp
        by_cases hqx : G.Adj q x
        · have hqy : ¬ G.Adj q y := fun hh => hqp (c2 q hq hqx hh)
          rw [zero_of h h1 hG hP (fun e => hP.indep p hp q hq (by rw [← e]; exact hy)) fun hh => hqy hh.symm,mul_zero]
        · rw [zero_of h h1 hG hP (fun e => hP.indep p hp q hq (by rw [← e]; exact hx)) fun hh => hqx hh.symm,zero_mul]
      · exact fun hh => absurd hp hh
    obtain ⟨d1,d2,d3⟩ := two ha.symm ha3 ha2.symm
    obtain ⟨_,_,d4⟩ := two ha.symm hb3 hb2.symm
    obtain ⟨e1,e2,d5⟩ := two ha3 hb3 hab
    obtain ⟨f1,f2,_⟩ := two hb3 ha3 hab.symm
    generalize (∑ p ∈ U, T l p ^ 2) = A at *
    generalize (∑ p ∈ U, T a p ^ 2) = B at *
    generalize (∑ p ∈ U, T b p ^ 2) = C at *
    generalize T l p = x at *
    generalize T a p = y at *
    generalize T b p = z at *
    have hyz : (0:ℝ) < y^2*z^2 := by positivity
    have q1 : (1-A)^2 = (x^2)^2 := by
      have : ((1-A)^2 - (x^2)^2) * (y^2*z^2) = 0 := by
        linear_combination (1-A)*(1-C)*d3 + (x*y)^2*d4 - (1-A)^2*d5
      linarith [(mul_eq_zero.mp this).resolve_right hyz.ne']
    have : (x^2 + (1-A)) * (x^2 - (1-A)) = 0 := by linear_combination -q1
    rcases mul_eq_zero.mp this with h7 | h7
    · linarith
    · nlinarith [sq_nonneg x]
  obtain ⟨p₀,hp₀,ha₀⟩ := hU
  have hle : T l p₀ < 0 := lt_of_le_of_ne (h.off _ _ fun e => hl (e ▸ hp₀)) ((hG _ _).mp ha₀).2
  refine ⟨-T l p₀,by linarith,fun p hp ha => ?_,?_,?_⟩
  · have e1 := (key p hp ha).trans (key p₀ hp₀ ha₀).symm
    have hle' : T l p < 0 := lt_of_le_of_ne (h.off _ _ fun e => hl (e ▸ hp)) ((hG _ _).mp ha).2
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e1 with h | h <;> linarith
  · have e2 : ∑ p ∈ U, T l p ^ 2 = ((U.filter fun p => G.Adj l p).card:ℝ) * T l p₀ ^ 2 := by
      rw [← nsmul_eq_mul,← sum_const,sum_filter]
      refine sum_congr rfl fun p hp => ?_
      split_ifs with ha
      · exact (key p hp ha).trans (key p₀ hp₀ ha₀).symm
      · rw [zero_of h h1 hG hP (fun e => hl (by rw [e]; exact hp)) ha]; norm_num
    have := key p₀ hp₀ ha₀
    rw [e2] at this
    linear_combination -this
  · have := key p₀ hp₀ ha₀
    linear_combination this

omit h h1 hG hP in
/-- An affine dependency supported on a given set. -/
theorem dependency {x : Fin n → E d} (Z : Finset (Fin n)) (hZ : d + 2 ≤ Z.card) :
    ∃ u : Fin n → ℝ, u ≠ 0 ∧ ∑ i, u i = 0 ∧ ∑ i, u i • x i = 0 ∧ ∀ i, i ∉ Z → u i = 0 := by
  let f : (Fin n → ℝ) →ₗ[ℝ] ℝ × E d × (↥(univ \ Z) → ℝ) :=
    { toFun := fun u => (∑ i, u i,∑ i, u i • x i,fun i => u i.val)
      map_add' := fun u v => by
        simp only [Pi.add_apply,add_smul,sum_add_distrib,Prod.mk_add_mk]; rfl
      map_smul' := fun c u => by
        simp only [Pi.smul_apply,smul_eq_mul,mul_smul,mul_sum,smul_sum,RingHom.id_apply,Prod.smul_mk]
        rfl }
  have hlt : Module.finrank ℝ (ℝ × E d × (↥(univ \ Z) → ℝ)) < Module.finrank ℝ (Fin n → ℝ) := by
    rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_self,Module.finrank_pi,Module.finrank_pi,
      Fintype.card_coe,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
      finrank_euclideanSpace_fin]
    have := card_le_univ Z
    rw [Fintype.card_fin] at this
    omega
  obtain ⟨u,hu,h0⟩ := (Submodule.ne_bot_iff _).mp (LinearMap.ker_ne_bot_of_finrank_lt (f := f) hlt)
  have hu : f u = 0 := hu
  exact ⟨u,h0,congrArg (fun p => p.1) hu,congrArg (fun p => p.2.1) hu,fun i hi =>
    congrFun (congrArg (fun p => p.2.2) hu) ⟨i,by simp [hi]⟩⟩

include hr in
theorem plane_count (hn : n + 1 ≤ U.card + 2 + r) (hd : d + 1 ≤ U.card) (hp : Points d T) (hσ : 1 ≤ σ) :
    ∃ s : ℕ, σ ≤ s ∧ ∃ w : ℝ, 0 < w ∧ w^2 = s - 1 ∧ (U.card:ℝ) = (s + w)^2 := by
  obtain ⟨l,hl,hs⟩ := hP.rich
  have hne : (U.filter fun p => G.Adj l p).Nonempty := card_pos.mp (by omega)
  obtain ⟨p₀,hp₀⟩ := hne
  obtain ⟨hpU,hpa⟩ := mem_filter.mp hp₀
  -- a second line
  obtain ⟨l',hl',hll⟩ : ∃ l' ∉ U, l ≠ l' := by
    have h3 := hP.three p₀ hpU l hpa.symm
    obtain ⟨a,ha,hal⟩ := exists_mem_ne (show 1 < (nbr G p₀).card from by
      change 1 < dg G p₀; omega) l
    exact ⟨a,fun hh => hP.indep _ hpU _ hh (mem_nbr.mp ha),hal.symm⟩
  obtain ⟨g,g0,g1,g2,g3⟩ := line_entries hr h h1 hG hP hn hl ⟨p₀,hpU,hpa⟩
  obtain ⟨x,hx⟩ := hp
  obtain ⟨u,u0,u1,u2,u3⟩ := dependency (x := x) (insert l U) (by rw [card_insert_of_notMem hl]; omega)
  have hconst : ∀ i, (T *ᵥ u) i = -∑ j, u j * ‖x j‖^2 := by
    intro i
    have e1 : ∀ j, T i j * u j = u j * (1-‖x i‖^2) + 2 * inner ℝ (x i) (u j • x j) - u j * ‖x j‖^2 := by
      intro j
      rw [hx,dist_eq_norm,norm_sub_sq_real,inner_smul_right]; ring
    rw [mulVec,dotProduct,sum_congr rfl fun j _ => e1 j,sum_sub_distrib,sum_add_distrib,← sum_mul,u1,
      ← mul_sum,← inner_sum,u2,inner_zero_right]
    ring
  generalize -∑ j, u j * ‖x j‖^2 = c at hconst
  have hU : ∀ p ∈ U, ∀ q ∈ U, p ≠ q → T p q = 0 := fun p hp q hq hpq =>
    zero_of h h1 hG hP hpq (hP.indep p hp q hq)
  have ul' : u l' = 0 := u3 l' (by simp [hll.symm,hl'])
  obtain ⟨a1,a2⟩ := rows_pair h.symm h1 hU hl hl' hll (fun i hi => u3 i fun hh => hi (by
    rcases mem_insert.mp hh with rfl | hh
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_insert_of_mem hh))) hconst
  have hsum : ∑ p ∈ U, T l p = -(((U.filter fun p => G.Adj l p).card:ℝ) * g) := by
    rw [← nsmul_eq_mul,← sum_const,sum_filter,← sum_neg_distrib]
    refine sum_congr rfl fun p hp => ?_
    split_ifs with ha
    · exact g1 p hp ha
    · rw [zero_of h h1 hG hP (fun e => hl (by rw [e]; exact hp)) ha,neg_zero]
  have hsu : ∑ p ∈ U, u p = U.card * c - (∑ p ∈ U, T l p) * u l := by
    rw [sum_congr rfl fun p hp => a1 p hp,sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,ul',
      sum_mul]
    simp
  have htot : u l + ∑ p ∈ U, u p = 0 := by
    rw [← u1,sum_support U hl hl' hll (f := u) fun i hi => u3 i fun hh => hi (by
      rcases mem_insert.mp hh with rfl | hh
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_insert_of_mem hh)),ul',zero_add]
  rw [ul',mul_zero,add_zero,g3,hsum] at a2
  rw [hsu,hsum] at htot
  generalize hsv : (U.filter fun p => G.Adj l p).card = s at *
  have hc0 : c ≠ 0 := by
    rintro rfl
    have h5 : u l = 0 := by
      have : -g^2 * u l = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (by nlinarith [pow_pos g0 2])
    apply u0
    funext i
    by_cases hi : i ∈ insert l U
    · rcases mem_insert.mp hi with rfl | hi
      · exact h5
      · rw [a1 i hi,h5,ul']; simp
    · exact u3 i hi
  refine ⟨s,hs,1/g,by positivity,?_,?_⟩
  · field_simp; linarith
  · have h6 : ((U.card:ℝ) * g^2 - (1+s*g)^2) * c = 0 := by
      linear_combination g^2 * htot + (1+s*g) * a2
    have h7 := (mul_eq_zero.mp h6).resolve_right hc0
    field_simp
    linarith

#print axioms plane_count
end ContactProofs.Search
