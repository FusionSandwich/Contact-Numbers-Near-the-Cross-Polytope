/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Elimination

/-! # An explicit lower bound for a positive minimum

Theorem `th:basin`. A positive minimum of an integer polynomial of degree at most four on a cube,
or on a closed part of a cube with no minimizer on its relative boundary, is not too small. -/

open Finset Filter Topology
noncomputable section
namespace ContactProofs.PaperA

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem degree_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p : MvPolynomial ι R) :
    (MvPolynomial.map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (MvPolynomial.support_map_subset f p)

/-- The value of an integer polynomial at a real point. -/
def val (F : MvPolynomial ι ℤ) (t : ι → ℝ) : ℝ := F.eval₂ (Int.castRingHom ℝ) t

theorem val_continuous (F : MvPolynomial ι ℤ) : Continuous (val F) := by
  unfold val
  simp only [MvPolynomial.eval₂_eq']
  fun_prop

theorem val_hasDerivAt (F : MvPolynomial ι ℤ) (t : ι → ℝ) (i : ι) :
    HasDerivAt (fun s => val F (Function.update t i s)) (val (MvPolynomial.pderiv i F) t) (t i) := by
  unfold val
  induction F using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval₂_C,MvPolynomial.pderiv_C,MvPolynomial.eval₂_zero]
    exact hasDerivAt_const _ _
  | add p q hp hq =>
    simp only [MvPolynomial.eval₂_add,map_add]
    exact hp.add hq
  | mul_X p j hp =>
    simp only [MvPolynomial.eval₂_mul,MvPolynomial.eval₂_X,Derivation.leibniz,MvPolynomial.pderiv_X,
      MvPolynomial.eval₂_add,smul_eq_mul]
    have h1 : HasDerivAt (fun s => Function.update t i s j) (if j = i then 1 else 0) (t i) := by
      by_cases h : j = i
      · subst h; simp only [Function.update_self,if_true]; exact hasDerivAt_id' (t j)
      · simpa [h] using hasDerivAt_const (t i) (t j)
    have h2 := hp.mul h1
    simp only [Function.update_eq_self] at h2
    refine h2.congr_deriv ?_
    by_cases h : j = i
    · subst h; simp; ring
    · simp [h,Pi.single_apply,Ne.symm h]; ring

theorem degree_pderiv (i : ι) (p : MvPolynomial ι ℤ) :
    (MvPolynomial.pderiv i p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum,map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun j hj => ?_
  rw [MvPolynomial.pderiv_monomial]
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans (le_trans ?_ (MvPolynomial.le_totalDegree hj))
  exact Finsupp.degree_mono tsub_le_self

/-- The cube of integral half-width `b`. -/
def cube (b : ℕ) : Set (ι → ℝ) := {t | ∀ i, |t i| ≤ b}

theorem cube_compact (b : ℕ) : IsCompact (cube b : Set (ι → ℝ)) := by
  have h : (cube b : Set (ι → ℝ)) = Set.pi Set.univ fun _ => Set.Icc (-(b:ℝ)) b := by
    ext t; simp only [cube,abs_le,Set.mem_pi,Set.mem_setOf_eq,Set.mem_Icc,Set.mem_univ,true_imp_iff]
  rw [h]
  exact isCompact_univ_pi fun _ => isCompact_Icc

/-- The perturbed polynomial. -/
def bent (F : MvPolynomial ι ℤ) (z : ℝ) (t : ι → ℝ) : ℝ := val F t + z*∑ i, t i^6

/-- First order conditions at a minimizer, in the interior or on a face of the cube. -/
theorem bent_critical {F : MvPolynomial ι ℤ} {z : ℝ} {b : ℕ} {t : ι → ℝ} (ht : t ∈ cube b)
    (hm : ∀ᶠ s in 𝓝[cube b] t, bent F z t ≤ bent F z s) (i : ι) :
    (6*z*t i^5 = -val (MvPolynomial.pderiv i F) t) ∨ t i = b ∨ t i = -b := by
  by_cases h1 : t i = b
  · exact Or.inr (Or.inl h1)
  by_cases h2 : t i = -b
  · exact Or.inr (Or.inr h2)
  left
  have h3 : -(b:ℝ) < t i ∧ t i < b := by
    have := abs_le.mp (ht i)
    exact ⟨lt_of_le_of_ne this.1 (Ne.symm h2),lt_of_le_of_ne this.2 h1⟩
  have hd : HasDerivAt (fun s => bent F z (Function.update t i s))
      (val (MvPolynomial.pderiv i F) t + z*(6*t i^5)) (t i) := by
    refine (val_hasDerivAt F t i).add (HasDerivAt.const_mul z ?_)
    have h4 : (fun s => ∑ j, Function.update t i s j^6) = fun s => s^6 + ∑ j ∈ univ.erase i, t j^6 := by
      ext s
      rw [← add_sum_erase _ _ (mem_univ i),Function.update_self]
      congr 1
      exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
    rw [h4]
    simpa using (hasDerivAt_pow 6 (t i)).add_const (∑ j ∈ univ.erase i, t j^6)
  have hloc : IsLocalMin (fun s => bent F z (Function.update t i s)) (t i) := by
    have hc : Tendsto (fun s => Function.update t i s) (𝓝 (t i)) (𝓝[cube b] t) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · have : Continuous fun s : ℝ => Function.update t i s := continuous_const.update i continuous_id
        simpa using this.tendsto (t i)
      · filter_upwards [Ioo_mem_nhds h3.1 h3.2] with s hs j
        by_cases hj : j = i
        · subst hj; rw [Function.update_self]; exact abs_le.mpr ⟨hs.1.le,hs.2.le⟩
        · rw [Function.update_of_ne hj]; exact ht j
    filter_upwards [hc.eventually hm] with s hs
    rwa [Function.update_eq_self]
  have := hloc.hasDerivAt_eq_zero hd
  linarith

/-- The three possible relations for one variable. -/
def relation (F : MvPolynomial ι ℤ) (b : ℕ) (τ : ι → Fin 3) (i : ι) : MvPolynomial ι (Polynomial ℤ) :=
  if τ i = 0 then MvPolynomial.map Polynomial.C (-MvPolynomial.pderiv i F)
  else if τ i = 1 then MvPolynomial.C (6*Polynomial.X*(b:Polynomial ℤ)^5)
  else MvPolynomial.C (-(6*Polynomial.X*(b:Polynomial ℤ)^5))

theorem eval_lift (F : MvPolynomial ι ℤ) (z : ℝ) (t : ι → ℝ) :
    (MvPolynomial.map Polynomial.C F).eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℝ) z) t = val F t := by
  rw [MvPolynomial.eval₂_map]
  exact congrArg (fun f : ℤ →+* ℝ => F.eval₂ f t) (RingHom.ext_int _ _)

/-- The explicit denominator. -/
def rootBound (N H : ℕ) (b : ℕ) : ℕ := (5^N).factorial *
  (6^(4*N+4) + H*b^4*(6+4*(H*b^4))^(4*N+4))^(5^N)

theorem ev_continuous_aux (Q : Polynomial ℤ) : Continuous fun y : ℝ => Q.eval₂ (Int.castRingHom ℝ) y :=
  Polynomial.continuous_eval₂ _ _

theorem ev_continuous (Q : Polynomial (Polynomial ℤ)) :
    Continuous fun a : ℝ × ℝ => ev a.1 a.2 Q := by
  simp only [ev,Polynomial.coe_eval₂RingHom]
  simp only [Polynomial.eval₂_eq_sum_range (p := Q),Polynomial.coe_eval₂RingHom]
  have h (i : ℕ) : Continuous fun a : ℝ × ℝ => (Q.coeff i).eval₂ (Int.castRingHom ℝ) a.2 :=
    (ev_continuous_aux _).comp continuous_snd
  fun_prop

theorem pair_limit {g : ℝ × ℝ → ℝ} (hg : Continuous g) {f : ℝ → ℝ} {μ : ℝ}
    (h : Tendsto f (𝓝[>] 0) (𝓝 μ)) : Tendsto (fun z => g (z,f z)) (𝓝[>] 0) (𝓝 (g (0,μ))) := by
  have h1 : Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun z : ℝ => (z,f z)) (𝓝[>] 0) (𝓝 ((0:ℝ),μ)) := h1.prodMk_nhds h
  exact (hg.tendsto _).comp h2

theorem ev_limit (Q : Polynomial (Polynomial ℤ)) {f : ℝ → ℝ} {μ : ℝ}
    (h : Tendsto f (𝓝[>] 0) (𝓝 μ)) : Tendsto (fun z => ev z (f z) Q) (𝓝[>] 0) (𝓝 (ev 0 μ Q)) :=
  pair_limit (g := fun a => ev a.1 a.2 Q) (ev_continuous Q) h

set_option maxHeartbeats 800000 in
theorem effective {F : MvPolynomial ι ℤ} (hF : F.totalDegree ≤ 4) {H b : ℕ}
    (hH : Len.ints.many F ≤ H) (hb : 1 ≤ b) (hHb : 6*b ≤ 4*H) {K : Set (ι → ℝ)} (hK : IsClosed K)
    (hKb : K ⊆ cube b) {t0 : ι → ℝ} (h0 : t0 ∈ K) (hmin : ∀ t ∈ K, val F t0 ≤ val F t)
    (hi : ∀ t ∈ K, val F t = val F t0 → K ∈ 𝓝[cube b] t) (hpos : 0 < val F t0) (h1 : val F t0 ≤ 1) :
    1 ≤ rootBound (Fintype.card ι) H b*val F t0 := by
  set μ := val F t0
  have hKc : IsCompact K := (cube_compact b).of_isClosed_subset hK hKb
  have hcont (z : ℝ) : Continuous (bent F z) := by
    unfold bent; exact (val_continuous F).add (by fun_prop)
  have hex (z : ℝ) : ∃ t ∈ K, ∀ s ∈ K, bent F z t ≤ bent F z s :=
    hKc.exists_isMinOn ⟨t0,h0⟩ (hcont z).continuousOn
  choose T hT hTm using hex
  set c := ∑ i, t0 i^6
  have hnear {z : ℝ} (hz : 0 < z) : μ ≤ val F (T z) ∧ val F (T z) ≤ μ + z*c := by
    refine ⟨hmin _ (hT z),?_⟩
    have h2 := hTm z t0 h0
    unfold bent at h2
    have h3 : 0 ≤ ∑ i, T z i^6 := sum_nonneg fun i _ => by positivity
    have := mul_nonneg hz.le h3
    linarith
  have hlim : Tendsto (fun z => val F (T z)) (𝓝[>] 0) (𝓝 μ) := by
    have h2 : Tendsto (fun z : ℝ => μ + z*c) (𝓝[>] 0) (𝓝 μ) := by
      have : Tendsto (fun z : ℝ => μ + z*c) (𝓝 0) (𝓝 (μ+0*c)) := by
        exact (Continuous.tendsto (by fun_prop) 0)
      rw [zero_mul,add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with z hz using (hnear hz).1
    · filter_upwards [self_mem_nhdsWithin] with z hz using (hnear hz).2
  -- the minimizers are eventually interior relative to the cube
  have hint : ∀ᶠ z in 𝓝[>] (0:ℝ), K ∈ 𝓝[cube b] (T z) := by
    by_contra hcon
    have hfr : ∃ᶠ z in 𝓝[>] (0:ℝ), ¬ K ∈ 𝓝[cube b] (T z) := not_eventually.mp hcon
    let 𝓕 := 𝓝[>] (0:ℝ) ⊓ 𝓟 {z | ¬ K ∈ 𝓝[cube b] (T z)}
    have : 𝓕.NeBot := frequently_mem_iff_neBot.mp hfr
    obtain ⟨s,hs,hc⟩ := hKc.exists_mapClusterPt (f := 𝓕) (u := T)
      (le_principal_iff.mpr (Filter.mem_map.mpr (Filter.Eventually.of_forall hT)))
    have hv : val F s = μ := by
      have h2 : MapClusterPt (val F s) 𝓕 (fun z => val F (T z)) :=
        hc.continuousAt_comp (val_continuous F).continuousAt
      have h3 : Tendsto (fun z => val F (T z)) 𝓕 (𝓝 μ) := hlim.mono_left inf_le_left
      have h4 : (𝓝 (val F s) ⊓ 𝓝 μ).NeBot := h2.neBot.mono (inf_le_inf_left _ h3)
      exact eq_of_nhds_neBot h4
    have h4 := hi s hs hv
    rw [← eventually_mem_set,← eventually_eventually_nhdsWithin] at h4
    have h5 : ∃ᶠ z in 𝓕, K ∈ 𝓝[cube b] (T z) := by
      obtain ⟨U,hU,hUs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp h4
      refine (hc.frequently hU).mono fun z hz => ?_
      exact hUs ⟨hz,hKb (hT z)⟩
    have h6 : ∀ᶠ z in 𝓕, ¬ K ∈ 𝓝[cube b] (T z) := mem_inf_of_right (mem_principal_self _)
    obtain ⟨z,hz1,hz2⟩ := (h5.and_eventually h6).exists
    exact hz2 hz1
  -- one type of relations holds for arbitrarily small parameters
  have htype : ∀ᶠ z in 𝓝[>] (0:ℝ), ∃ τ : ι → Fin 3, ∀ i, 6*z*T z i^5 =
      (relation F b τ i).eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℝ) z) (T z) := by
    filter_upwards [hint] with z hz
    have h2 := bent_critical (F := F) (z := z) (hKb (hT z)) (by
      filter_upwards [hz] with s hs using hTm z s hs)
    have h3 : ∀ i, ∃ τ : Fin 3, 6*z*T z i^5 = (relation F b (fun _ => τ) i).eval₂
        (Polynomial.eval₂RingHom (Int.castRingHom ℝ) z) (T z) := by
      intro i
      rcases h2 i with h | h | h
      · refine ⟨0,?_⟩
        rw [h,relation,if_pos rfl,eval_lift]
        unfold val; rw [MvPolynomial.eval₂_neg]
      · refine ⟨1,?_⟩
        rw [h,relation,if_neg (by decide),if_pos rfl]
        simp
      · refine ⟨2,?_⟩
        rw [h,relation,if_neg (by decide),if_neg (by decide)]
        simp; ring
    choose τ hτ using h3
    exact ⟨τ,fun i => by rw [hτ i]; rfl⟩
  obtain ⟨τ,hτ⟩ : ∃ τ : ι → Fin 3, ∃ᶠ z in 𝓝[>] (0:ℝ), ∀ i, 6*z*T z i^5 =
      (relation F b τ i).eval₂ (Polynomial.eval₂RingHom (Int.castRingHom ℝ) z) (T z) := by
    by_contra! hcon
    have h2 := (eventually_all.mpr hcon).and htype
    obtain ⟨z,h3,τ,h4⟩ := h2.exists
    obtain ⟨i,hi⟩ := h3 τ
    exact hi (h4 i)
  have h6 : Len.ints.poly.ν (6 : Polynomial ℤ) ≤ 6 := by simpa using Len.ints.poly.nat 6
  have h6X : Len.ints.poly.ν (6*Polynomial.X : Polynomial ℤ) ≤ 6 :=
    (Len.ints.poly.mul _ _).trans (by have := Len.ints.poly_X; nlinarith)
  have hface : Len.ints.poly.ν (6*Polynomial.X*(b:Polynomial ℤ)^5) ≤ 4*(H*b^4) := by
    refine (Len.ints.poly.mul _ _).trans ?_
    have h7 := (Len.ints.poly.pow (b:Polynomial ℤ) 5).trans
      (Nat.pow_le_pow_left (Len.ints.poly.nat b) 5)
    refine (Nat.mul_le_mul h6X h7).trans ?_
    calc 6*b^5 = (6*b)*b^4 := by ring
      _ ≤ (4*H)*b^4 := Nat.mul_le_mul_right _ hHb
      _ = _ := by ring
  have hHb4 : H ≤ H*b^4 := Nat.le_mul_of_pos_right _ (by positivity)
  obtain ⟨P,hP0,hPA,hP⟩ := eliminate (Z := 6*Polynomial.X) h6X (by simp)
    (g := relation F b τ) (G := 4*(H*b^4)) (H := H*b^4) (F := MvPolynomial.map Polynomial.C F)
    (fun i => by
      unfold relation
      split_ifs
      · refine (degree_map _ _).trans ?_
        rw [MvPolynomial.totalDegree_neg]
        exact (degree_pderiv i F).trans hF
      · rw [MvPolynomial.totalDegree_C]; omega
      · rw [MvPolynomial.totalDegree_C]; omega)
    (fun i => by
      unfold relation
      split_ifs
      · refine (Len.ints.multi_map Len.ints.poly _ Len.ints.poly_C _).trans ?_
        rw [Len.many_neg]
        exact (Len.ints.multi_pderiv i F hF).trans (Nat.mul_le_mul_left _ (hH.trans hHb4))
      · exact (Len.ints.poly.many_monomial _ _).trans hface
      · refine (Len.ints.poly.many_monomial _ _).trans ?_
        rw [Len.ints.poly.neg]; exact hface)
    ((degree_map _ _).trans hF)
    ((Len.ints.multi_map Len.ints.poly _ Len.ints.poly_C _).trans (hH.trans hHb4))
  have hPA' : Len.ints.poly.poly.ν P ≤ rootBound (Fintype.card ι) H b := by rw [rootBound]; exact hPA
  clear hPA
  generalize rootBound (Fintype.card ι) H b = A at hPA' ⊢
  obtain ⟨m,Q,hQ,hQ0,hQA⟩ := Len.ints.poly.strip hP0
  have hzero : ∃ᶠ z in 𝓝[>] (0:ℝ), ev z (val F (T z)) Q = 0 := by
    refine (hτ.and_eventually self_mem_nhdsWithin).mono fun z hz => ?_
    have h2 := hP z (T z) (fun i => by rw [← hz.1 i]; simp)
    rw [eval_lift,hQ,map_mul,map_pow] at h2
    have h3 : ev z (val F (T z)) Polynomial.X = z := by simp [ev]
    rw [h3] at h2
    exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ (ne_of_gt hz.2))
  have hl := ev_limit Q hlim
  have h8 : ev 0 μ Q = 0 := by
    by_contra hne
    exact hzero (hl.eventually_ne hne)
  have h9 : (Q.coeff 0).eval₂ (Int.castRingHom ℝ) μ = 0 := by
    rw [← h8]
    simp [ev,Polynomial.eval₂_at_zero]
  have h10 := ((Len.ints.poly.poly_coeff Q 0).trans hQA).trans hPA'
  exact root_large hQ0 h10 hpos h1 h9

#print axioms effective
end ContactProofs.PaperA
