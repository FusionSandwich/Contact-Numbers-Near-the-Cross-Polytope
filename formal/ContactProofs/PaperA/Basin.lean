/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.EffectiveMin
import ContactProofs.PaperA.Align
import ContactProofs.PaperA.SiteBounds

/-! # Theorem `th:basin`

An explicit tolerance below which the short pairs of a separated set with at least `f_d(n)` of them
are exactly the contacts of a maximizer, for every size and dimension. -/

open Finset Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {n d : ℕ}

/-- Ordered pairs of labels. -/
abbrev Pairs (n : ℕ) := {a : Fin n × Fin n // a.1 < a.2}

/-- The coordinates and the slack variables. -/
abbrev Slots (n d : ℕ) := (Fin n × Fin d) ⊕ Pairs n

theorem pairs_card (n : ℕ) : Fintype.card (Pairs n) = n.choose 2 := by
  have h1 : Fintype.card (Pairs n) = ((univ : Finset (Sym2 (Fin n))).filter fun e => ¬ e.IsDiag).card := by
    rw [Fintype.card_subtype]
    refine card_bij (fun a _ => s(a.1,a.2)) ?_ ?_ ?_
    · intro a ha
      simp only [mem_filter,mem_univ,true_and,Sym2.mk_isDiag_iff] at ha ⊢
      exact ha.ne
    · intro a ha b hb h
      simp only [mem_filter,mem_univ,true_and] at ha hb
      rcases Sym2.eq_iff.mp h with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · exact Prod.ext h1 h2
      · rw [h1,h2] at ha; exact absurd hb ha.asymm
    · intro e he
      induction e using Sym2.ind with
      | _ x y =>
        simp only [mem_filter,mem_univ,true_and,Sym2.mk_isDiag_iff] at he
        rcases lt_or_gt_of_ne he with h | h
        · exact ⟨(x,y),by simpa using h,rfl⟩
        · exact ⟨(y,x),by simpa using h,Sym2.eq_swap⟩
  rw [h1]
  have := Sym2.card_subtype_not_diag (α := Fin n)
  rw [Fintype.card_subtype,Fintype.card_fin] at this
  exact this

theorem slots_card (n d : ℕ) : Fintype.card (Slots n d) = n*d + n.choose 2 := by
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,pairs_card]

/-- The squared distance of two labels. -/
def gapPoly (d : ℕ) (a : Pairs n) : MvPolynomial (Slots n d) ℤ :=
  ∑ k, (MvPolynomial.X (Sum.inl (a.1.1,k)) - MvPolynomial.X (Sum.inl (a.1.2,k)))^2

/-- The error of one pair. -/
def errPoly (T : Finset (Fin n × Fin n)) (a : Pairs n) : MvPolynomial (Slots n d) ℤ :=
  if a.1 ∈ T then gapPoly d a - 1 else gapPoly d a - 1 - MvPolynomial.X (Sum.inr a)^2

/-- The sum of squares whose zeros are the separated realizations of the edges in `T`. -/
def fitPoly (d : ℕ) (T : Finset (Fin n × Fin n)) : MvPolynomial (Slots n d) ℤ :=
  ∑ a, errPoly T a^2

theorem gapPoly_len (a : Pairs n) : Len.ints.multi.ν (gapPoly d a) ≤ 4*d := by
  refine (Len.sum _ _ _).trans ?_
  have h (k : Fin d) : Len.ints.multi.ν ((MvPolynomial.X (Sum.inl (a.1.1,k)) -
      MvPolynomial.X (Sum.inl (a.1.2,k)) : MvPolynomial (Slots n d) ℤ)^2) ≤ 4 := by
    refine (Len.pow _ _ _).trans ?_
    have h1 := (Len.ints.multi.sub (MvPolynomial.X (Sum.inl (a.1.1,k)) : MvPolynomial (Slots n d) ℤ)
      (MvPolynomial.X (Sum.inl (a.1.2,k)))).trans
      (Nat.add_le_add (Len.ints.multi_X _) (Len.ints.multi_X _))
    exact Nat.pow_le_pow_left h1 2
  refine (sum_le_sum fun k _ => h k).trans ?_
  simp [mul_comm]

theorem errPoly_len (T : Finset (Fin n × Fin n)) (a : Pairs n) :
    Len.ints.multi.ν (errPoly (d := d) T a) ≤ 4*d+2 := by
  have h1 := gapPoly_len (d := d) a
  have h2 := (Len.ints.multi (ι := Slots n d)).one
  have h3 := (Len.ints.multi.sub (gapPoly d a) 1).trans (Nat.add_le_add h1 h2)
  unfold errPoly
  split_ifs
  · exact h3.trans (by omega)
  · refine (Len.ints.multi.sub _ _).trans ((Nat.add_le_add h3 ?_).trans (le_refl (4*d+1+1)))
    refine (Len.pow _ _ _).trans ?_
    exact (Nat.pow_le_pow_left (Len.ints.multi_X _) 2).trans (by norm_num)

theorem fitPoly_len (T : Finset (Fin n × Fin n)) :
    Len.ints.many (fitPoly d T) ≤ n^2*(4*d+2)^2 := by
  refine (Len.sum Len.ints.multi _ _).trans ?_
  refine (sum_le_sum fun a _ => (Len.pow _ _ _).trans (Nat.pow_le_pow_left (errPoly_len T a) 2)).trans ?_
  rw [sum_const,smul_eq_mul,card_univ]
  refine Nat.mul_le_mul_right _ ?_
  refine (Fintype.card_subtype_le _).trans ?_
  rw [Fintype.card_prod,Fintype.card_fin,sq]

theorem fitPoly_degree (T : Finset (Fin n × Fin n)) : (fitPoly d T).totalDegree ≤ 4 := by
  have hX (i : Slots n d) : (MvPolynomial.X i : MvPolynomial (Slots n d) ℤ).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_X i).le
  have h1 (a : Pairs n) : (gapPoly d a).totalDegree ≤ 2 := by
    refine MvPolynomial.totalDegree_finsetSum_le fun k _ => ?_
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    have := (MvPolynomial.totalDegree_sub (MvPolynomial.X (Sum.inl (a.1.1,k)))
      (MvPolynomial.X (Sum.inl (a.1.2,k)) : MvPolynomial (Slots n d) ℤ)).trans (max_le (hX _) (hX _))
    omega
  have h2 (a : Pairs n) : (gapPoly d a - 1).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le (h1 a) (by rw [MvPolynomial.totalDegree_one]; omega))
  have h3 (a : Pairs n) : (errPoly (d := d) T a).totalDegree ≤ 2 := by
    unfold errPoly
    split_ifs
    · exact h2 a
    · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (h2 a) ?_)
      refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      have := hX (Sum.inr a)
      omega
  refine MvPolynomial.totalDegree_finsetSum_le fun a _ => ?_
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  have := h3 a
  omega

/-- The labelled configuration in the coordinates. -/
def config (t : Slots n d → ℝ) : Vel d n :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 fun k => t (Sum.inl (i,k))

theorem config_continuous : Continuous (config : (Slots n d → ℝ) → Vel d n) := by
  unfold config; fun_prop

theorem gapPoly_val (a : Pairs n) (t : Slots n d → ℝ) :
    val (gapPoly d a) t = dist (config t a.1.1) (config t a.1.2)^2 := by
  rw [EuclideanSpace.dist_eq,Real.sq_sqrt (by positivity)]
  simp only [val,gapPoly,MvPolynomial.eval₂_sum,MvPolynomial.eval₂_pow,MvPolynomial.eval₂_sub,
    MvPolynomial.eval₂_X]
  refine sum_congr rfl fun k _ => ?_
  rw [Real.dist_eq,sq_abs]; rfl

theorem errPoly_val (T : Finset (Fin n × Fin n)) (a : Pairs n) (t : Slots n d → ℝ) :
    val (errPoly T a) t = if a.1 ∈ T then dist (config t a.1.1) (config t a.1.2)^2 - 1
      else dist (config t a.1.1) (config t a.1.2)^2 - 1 - t (Sum.inr a)^2 := by
  rw [← gapPoly_val]
  unfold errPoly val
  split_ifs <;> simp

theorem fitPoly_val (T : Finset (Fin n × Fin n)) (t : Slots n d → ℝ) :
    val (fitPoly d T) t = ∑ a, val (errPoly T a) t^2 := by
  simp only [val,fitPoly,MvPolynomial.eval₂_sum,MvPolynomial.eval₂_pow]

theorem fitPoly_nonneg (T : Finset (Fin n × Fin n)) (t : Slots n d → ℝ) : 0 ≤ val (fitPoly d T) t := by
  rw [fitPoly_val]; exact sum_nonneg fun _ _ => sq_nonneg _

/-- A zero is a separated realization. -/
theorem fitPoly_zero {T : Finset (Fin n × Fin n)} (hT : ∀ a ∈ T, a.1 < a.2) {t : Slots n d → ℝ}
    (h : val (fitPoly d T) t = 0) : SepL (config t).ofLp ∧ T ⊆ pairsL 0 (config t).ofLp := by
  rw [fitPoly_val,sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at h
  have h1 (a : Pairs n) := pow_eq_zero_iff two_ne_zero |>.mp (h a (mem_univ a))
  simp only [errPoly_val] at h1
  have h2 (a : Pairs n) : 1 ≤ dist (config t a.1.1) (config t a.1.2)^2 := by
    have := h1 a
    split_ifs at this
    · linarith
    · linarith [sq_nonneg (t (Sum.inr a))]
  constructor
  · intro i j hij
    have key : 1 ≤ dist (config t i) (config t j)^2 := by
      rcases lt_or_gt_of_ne hij with h | h
      · exact h2 ⟨(i,j),h⟩
      · rw [dist_comm]; exact h2 ⟨(j,i),h⟩
    exact le_of_sq_le_sq (by rwa [one_pow]) dist_nonneg
  · intro a ha
    have := h1 ⟨a,hT a ha⟩
    rw [if_pos ha] at this
    exact mem_pairsL.mpr ⟨hT a ha,by change dist (config t a.1) (config t a.2)^2 ≤ _; linarith⟩

/-- The point of the cube given by a configuration. -/
def slots (x : Fin n → E d) : Slots n d → ℝ :=
  Sum.elim (fun a => x a.1 a.2) fun a => Real.sqrt (dist (x a.1.1) (x a.1.2)^2 - 1)

theorem config_slots (x : Fin n → E d) (i : Fin n) : config (slots x) i = x i := rfl

theorem slots_val {δ : ℝ} (hδ : 0 ≤ δ) {x : Fin n → E d} (hx : SepL x) :
    val (fitPoly d (pairsL δ x)) (slots x) ≤ (pairsL δ x).card*δ^2 := by
  rw [fitPoly_val]
  have h1 (a : Pairs n) : val (errPoly (pairsL δ x) a) (slots x)^2 ≤
      if a.1 ∈ pairsL δ x then δ^2 else 0 := by
    have h2 := hx _ _ a.2.ne
    rw [errPoly_val]
    simp only [config_slots]
    split_ifs with h
    · have := (mem_pairsL.mp h).2
      refine pow_le_pow_left₀ (by nlinarith) (by linarith) 2
    · have h3 : slots x (Sum.inr a)^2 = dist (x a.1.1) (x a.1.2)^2 - 1 := by
        change Real.sqrt _^2 = _
        rw [Real.sq_sqrt (by nlinarith)]
      rw [h3]; simp
  refine (sum_le_sum fun a _ => h1 a).trans (le_of_eq ?_)
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  congr 2
  refine card_bij (fun a _ => a.1) (fun a ha => (mem_filter.mp ha).2) (fun a _ b _ h => Subtype.ext h) ?_
  intro a ha
  exact ⟨⟨a,(mem_pairsL.mp ha).1⟩,by simpa using ha,rfl⟩

/-- The explicit denominator `A` of Theorem `th:basin`. -/
def basinBound (d n : ℕ) : ℕ := rootBound (n*d+n.choose 2) (n^2*(4*d+2)^2) (10*n^2)

/-- A connected configuration, moved to the origin, lies in the cube. -/
theorem slots_cube {δ : ℝ} (hδ : δ ≤ 3) {p : Fin n → E d} (hp : SepL p) (hc : ShortConn δ p) (o : Fin n) :
    slots (fun i => p i - p o) ∈ cube (10*n^2) := by
  have hn : (1:ℝ) ≤ n := by
    have : 1 ≤ n := by have := o.2; omega
    exact_mod_cast this
  have h0 (i) : ‖p i - p o‖ ≤ 2*n := by rw [← dist_eq_norm]; exact hc.bounded hδ o i
  rintro (⟨i,k⟩ | a)
  · change |(p i - p o) k| ≤ _
    have h1 := (PiLp.norm_apply_le (p i - p o) k).trans (h0 i)
    rw [Real.norm_eq_abs] at h1
    push_cast; nlinarith
  · change |Real.sqrt _| ≤ _
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have h1 : dist (p a.1.1 - p o) (p a.1.2 - p o) ≤ 4*n := by
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [h0 a.1.1,h0 a.1.2])
    have h2 := pow_le_pow_left₀ dist_nonneg h1 2
    push_cast; nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ n^2) (by nlinarith : (0:ℝ) ≤ (n:ℝ)^2-1)]

theorem basinBound_pos (d n : ℕ) : 1 ≤ basinBound d n := by
  unfold basinBound rootBound
  exact Nat.mul_pos (Nat.factorial_pos _) (pow_pos (Nat.add_pos_left (by positivity) _) _)

theorem basin_tolerance (hn : 1 ≤ n) {δ : ℝ} (h0 : 0 ≤ δ) (hδ : n^2*δ^2*basinBound d n < 1) : δ ≤ 1 := by
  have h1 : (1:ℝ) ≤ basinBound d n := by exact_mod_cast basinBound_pos d n
  have h2 : (1:ℝ) ≤ n := by exact_mod_cast hn
  by_contra! h
  have h3 : 1 ≤ (n:ℝ)^2*δ^2 := by nlinarith [mul_le_mul h2 h.le zero_le_one (by positivity),mul_pow (n:ℝ) δ 2]
  nlinarith

theorem basin_effective (hn : 1 ≤ n) (hd : 1 ≤ d) (T : Finset (Fin n × Fin n)) {K : Set (Slots n d → ℝ)}
    (hK : IsClosed K) (hKb : K ⊆ cube (10*n^2)) {t0 : Slots n d → ℝ} (h0 : t0 ∈ K)
    (hmin : ∀ t ∈ K, val (fitPoly d T) t0 ≤ val (fitPoly d T) t)
    (hi : ∀ t ∈ K, val (fitPoly d T) t = val (fitPoly d T) t0 → K ∈ 𝓝[cube (10*n^2)] t)
    (hpos : 0 < val (fitPoly d T) t0) (h1 : val (fitPoly d T) t0 ≤ 1) :
    1 ≤ basinBound d n*val (fitPoly d T) t0 := by
  have := effective (fitPoly_degree T) (fitPoly_len T) (b := 10*n^2) (by nlinarith)
    (by
      have h36 : 6^2 ≤ (4*d+2)^2 := Nat.pow_le_pow_left (by omega) 2
      have := Nat.mul_le_mul_left (n^2) h36
      omega) hK hKb h0 hmin hi hpos h1
  rwa [slots_card] at this

theorem pairs_le {δ : ℝ} (p : Fin n → E d) : ((pairsL δ p).card : ℝ) ≤ (n:ℝ)^2 := by
  have := card_le_univ (pairsL δ p)
  rw [Fintype.card_prod,Fintype.card_fin] at this
  rw [sq]; exact_mod_cast this

/-- A connected configuration with a small tolerance has an exact realization. -/
theorem basin_connected (hn : 1 ≤ n) (hd : 1 ≤ d) {δ : ℝ} (h0 : 0 ≤ δ)
    (hδ : n^2*δ^2*basinBound d n < 1) {p : Fin n → E d} (hp : SepL p) (hc : ShortConn δ p) :
    ∃ q : Fin n → E d, SepL q ∧ pairsL δ p ⊆ pairsL 0 q := by
  have hδ1 := basin_tolerance hn h0 hδ
  let o : Fin n := ⟨0,hn⟩
  set x : Fin n → E d := fun i => p i - p o
  have hdist (i j) : dist (x i) (x j) = dist (p i) (p j) := by simp [x]
  have hx : SepL x := fun i j hij => by rw [hdist]; exact hp i j hij
  have hpairs : pairsL δ x = pairsL δ p := by ext a; rw [mem_pairsL,mem_pairsL,hdist]
  have hcube := slots_cube (by linarith) hp hc o
  obtain ⟨t,ht,hmin⟩ := (cube_compact (ι := Slots n d) (10*n^2)).exists_isMinOn ⟨_,hcube⟩
    (val_continuous (fitPoly d (pairsL δ p))).continuousOn
  have h1 : val (fitPoly d (pairsL δ p)) t ≤ n^2*δ^2 := by
    refine (hmin hcube).trans ?_
    have := slots_val h0 hx
    rw [hpairs] at this
    exact this.trans (mul_le_mul_of_nonneg_right (pairs_le p) (sq_nonneg _))
  have hB : (1:ℝ) ≤ basinBound d n := by exact_mod_cast basinBound_pos d n
  have hz : val (fitPoly d (pairsL δ p)) t = 0 := by
    by_contra hne
    have hpos := lt_of_le_of_ne (fitPoly_nonneg _ _) (Ne.symm hne)
    have h2 := basin_effective hn hd (pairsL δ p) (cube_compact _).isClosed subset_rfl ht
      (fun s hs => hmin hs) (fun _ _ _ => self_mem_nhdsWithin) hpos (h1.trans (by nlinarith [sq_nonneg ((n:ℝ)*δ)]))
    nlinarith
  obtain ⟨h2,h3⟩ := fitPoly_zero (fun a ha => (mem_pairsL.mp ha).1) hz
  exact ⟨_,h2,h3⟩

/-- First assertion of Theorem `th:basin`. -/
theorem basin_graph (hn : 1 ≤ n) (hd : 1 ≤ d) {f : ℕ}
    (hmax : ∀ p : Fin n → E d, SepL p → (pairsL 0 p).card ≤ f) {δ : ℝ} (h0 : 0 ≤ δ)
    (hδ : n^2*δ^2*basinBound d n < 1) {p : Fin n → E d} (hp : SepL p) (hc : f ≤ (pairsL δ p).card) :
    ShortConn δ p ∧ (pairsL δ p).card = f ∧ ∃ q : Fin n → E d, SepL q ∧ pairsL 0 q = pairsL δ p := by
  have key := merge_bound h0 (f := f) (fun p hp hc => by
    obtain ⟨q,h1,h2⟩ := basin_connected hn hd h0 hδ hp hc
    exact (card_le_card h2).trans (hmax q h1)) p hp
  have h1 := key.2 hc
  obtain ⟨q,h2,h3⟩ := basin_connected hn hd h0 hδ hp h1
  exact ⟨h1,le_antisymm key.1 hc,q,h2,(eq_of_subset_of_card_le h3 ((hmax q h2).trans hc)).symm⟩

theorem residual_sq {q : Fin n → E d} (hq : SepL q) (z : Vel d n) : ‖residual q z‖^2 =
    ∑ a ∈ pairsL 0 q, (dist (q a.1 + z a.1) (q a.2 + z a.2)^2 - 1)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,← sum_filter_add_sum_filter_not univ (· ∈ pairsL 0 q),
    sum_eq_zero (s := univ.filter (· ∉ pairsL 0 q)),add_zero]
  · refine sum_congr (by ext; simp) fun a ha => ?_
    rw [residual_apply hq z ha]
  · intro a ha
    have := (mem_filter.mp ha).2
    rw [residual,PiLp.add_apply,edgeMap_apply,edgeForm_apply,if_neg this,if_neg this]; ring

/-- The exact realizations of a graph, as a subset of configuration space. -/
def realizations (d : ℕ) (T : Finset (Fin n × Fin n)) : Set (Vel d n) :=
  {q | SepL q.ofLp ∧ T ⊆ pairsL 0 q.ofLp}

theorem realizations_closed {T : Finset (Fin n × Fin n)} (hT : ∀ a ∈ T, a.1 < a.2) :
    IsClosed (realizations d T) := by
  have h : realizations d T = (⋂ i, ⋂ j, ⋂ (_ : i ≠ j), {q : Vel d n | 1 ≤ dist (q i) (q j)}) ∩
      ⋂ a ∈ T, {q : Vel d n | dist (q a.1) (q a.2)^2 ≤ 1+0} := by
    ext q
    simp only [realizations,SepL,Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_iInter]
    refine and_congr Iff.rfl ⟨fun h a ha => (mem_pairsL.mp (h ha)).2,
      fun h a ha => mem_pairsL.mpr ⟨hT a ha,h a ha⟩⟩
  rw [h]
  refine IsClosed.inter ?_ ?_
  · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le continuous_const (by fun_prop)
  · exact isClosed_biInter fun a _ => isClosed_le (by fun_prop) continuous_const

theorem realizations_move {T : Finset (Fin n × Fin n)} {q : Vel d n} (hq : q ∈ realizations d T)
    (g : E d ≃ᵢ E d) : WithLp.toLp 2 (g ∘ q.ofLp) ∈ realizations d T := by
  have h (i j) : dist (g (q i)) (g (q j)) = dist (q i) (q j) := g.isometry.dist_eq _ _
  refine ⟨fun i j hij => ?_,fun a ha => ?_⟩
  · change 1 ≤ dist (g (q i)) (g (q j)); rw [h]; exact hq.1 i j hij
  · have := mem_pairsL.mp (hq.2 ha)
    refine mem_pairsL.mpr ⟨this.1,?_⟩
    change dist (g (q a.1)) (g (q a.2))^2 ≤ _; rw [h]; exact this.2

/-- A nearest exact realization differs by an aligned displacement. -/
theorem nearest_aligned {T : Finset (Fin n × Fin n)} {q x : Vel d n} (hq : q ∈ realizations d T)
    (hd : Metric.infDist x (realizations d T) = dist x q) : x - q ∈ aligned q.ofLp := by
  refine best_aligned (x := x.ofLp) fun h => ?_
  have h1 : spread x.ofLp q.ofLp = dist x q^2 := by rw [spread_eq,dist_eq_norm]; rfl
  have h2 : spread (h ∘ x.ofLp) q.ofLp = dist x (WithLp.toLp 2 (h.symm ∘ q.ofLp))^2 := by
    rw [dist_eq_norm,PiLp.norm_sq_eq_of_L2]
    refine sum_congr rfl fun i _ => ?_
    change dist (h (x i)) (q i)^2 = ‖x i - h.symm (q i)‖^2
    rw [← dist_eq_norm,← h.isometry.dist_eq (x i),h.apply_symm_apply]
  rw [h1,h2,← hd]
  exact pow_le_pow_left₀ Metric.infDist_nonneg
    (Metric.infDist_le_dist_of_mem (realizations_move hq h.symm)) 2

/-- Second assertion of Theorem `th:basin`. -/
theorem basin_distance (hn : 1 ≤ n) (hd : 1 ≤ d) {f : ℕ}
    (hmax : ∀ p : Fin n → E d, SepL p → (pairsL 0 p).card ≤ f) {a R e : ℝ} (ha : 0 < a) (hR : 0 < R)
    (he : 0 < e) (hloc : ∀ q : Fin n → E d, SepL q → (pairsL 0 q).card = f → ∀ z ∈ aligned q,
      ‖z‖ ≤ R → a*‖z‖^e ≤ ‖residual q z‖) {δ : ℝ} (h0 : 0 ≤ δ)
    (hδ : n^2*δ^2*basinBound d n < 1) (hδ2 : f*δ^2 < a^2*(R^e)^2) {p : Fin n → E d} (hp : SepL p)
    (hc : f ≤ (pairsL δ p).card) : ∃ q : Fin n → E d, SepL q ∧ pairsL 0 q = pairsL δ p ∧
      ‖(WithLp.toLp 2 (p - q) : Vel d n)‖ ≤ (Real.sqrt f*δ/a)^(1/e) := by
  obtain ⟨hconn,hcard,q0,hq0,hq0'⟩ := basin_graph hn hd hmax h0 hδ hp hc
  set T := pairsL δ p with hTdef
  have hT : ∀ a ∈ T, a.1 < a.2 := fun a ha => (mem_pairsL.mp ha).1
  have hZne : (realizations d T).Nonempty := ⟨WithLp.toLp 2 q0,hq0,hq0'.symm.subset⟩
  have hZc := realizations_closed (d := d) hT
  have hgraph {q : Vel d n} (hq : q ∈ realizations d T) : pairsL 0 q.ofLp = T :=
    (eq_of_subset_of_card_le hq.2 ((hmax _ hq.1).trans hc)).symm
  have hδ1 := basin_tolerance hn h0 hδ
  -- the edge terms of the polynomial bound the residual
  have hres {q x : Vel d n} {u : ℝ} (hq : q ∈ realizations d T)
      (hx : ∑ a ∈ T, (dist (x a.1) (x a.2)^2 - 1)^2 ≤ u) : ‖residual q.ofLp (x-q)‖^2 ≤ u := by
    rw [residual_sq hq.1,hgraph hq]
    refine le_trans (le_of_eq (sum_congr rfl fun a _ => ?_)) hx
    have h1 (i) : q.ofLp i + (x-q) i = x i := by rw [PiLp.sub_apply]; abel
    rw [h1,h1]
  have hedge (t : Slots n d → ℝ) : ∑ a ∈ T, (dist (config t a.1) (config t a.2)^2 - 1)^2 ≤
      val (fitPoly d T) t := by
    rw [fitPoly_val]
    have h1 : ∑ a ∈ T, (dist (config t a.1) (config t a.2)^2 - 1)^2 =
        ∑ a ∈ (univ : Finset (Pairs n)).filter (fun a => a.1 ∈ T), val (errPoly T a) t^2 := by
      symm
      refine sum_bij (fun a _ => a.1) (fun a ha => (mem_filter.mp ha).2)
        (fun a _ b _ h => Subtype.ext h) (fun a ha => ⟨⟨a,hT a ha⟩,by simpa using ha,rfl⟩) ?_
      intro a ha
      rw [errPoly_val,if_pos (mem_filter.mp ha).2]
    rw [h1]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
  let o : Fin n := ⟨0,hn⟩
  set x : Fin n → E d := fun i => p i - p o
  have hdist (i j) : dist (x i) (x j) = dist (p i) (p j) := by simp [x]
  have hx : SepL x := fun i j hij => by rw [hdist]; exact hp i j hij
  have hpairs : pairsL δ x = T := by ext a; rw [mem_pairsL,hTdef,mem_pairsL,hdist]
  have hcube := slots_cube (by linarith) hp hconn o
  have hval : val (fitPoly d T) (slots x) ≤ f*δ^2 := by
    have := slots_val h0 hx
    rwa [hpairs,hcard] at this
  have hB : (1:ℝ) ≤ basinBound d n := by exact_mod_cast basinBound_pos d n
  have hfn : (f:ℝ)*δ^2 ≤ n^2*δ^2 := by
    rw [← hcard]; exact mul_le_mul_of_nonneg_right (pairs_le p) (sq_nonneg _)
  -- the input is close to an exact realization
  have hclose : Metric.infDist (config (slots x)) (realizations d T) < R := by
    by_contra! hfar
    let K : Set (Slots n d → ℝ) := cube (10*n^2) ∩ {t | R ≤ Metric.infDist (config t) (realizations d T)}
    have hcont : Continuous fun t : Slots n d → ℝ => Metric.infDist (config t) (realizations d T) :=
      (Metric.continuous_infDist_pt _).comp config_continuous
    have hKc : IsCompact K := (cube_compact _).inter_right (isClosed_le continuous_const hcont)
    obtain ⟨t,ht,hmin⟩ := hKc.exists_isMinOn ⟨slots x,hcube,hfar⟩
      (val_continuous (fitPoly d T)).continuousOn
    have h1 : val (fitPoly d T) t ≤ f*δ^2 := (hmin ⟨hcube,hfar⟩).trans hval
    have hpos : 0 < val (fitPoly d T) t := by
      refine lt_of_le_of_ne (fitPoly_nonneg _ _) fun h => ?_
      obtain ⟨h2,h3⟩ := fitPoly_zero hT h.symm
      have h4 : config t ∈ realizations d T := ⟨h2,h3⟩
      have h5 := ht.2
      rw [Set.mem_setOf_eq,Metric.infDist_zero_of_mem h4] at h5
      linarith
    have hint : ∀ s ∈ K, val (fitPoly d T) s = val (fitPoly d T) t → K ∈ 𝓝[cube (10*n^2)] s := by
      intro s hs hv
      have hlt : R < Metric.infDist (config s) (realizations d T) := by
        refine lt_of_le_of_ne hs.2 fun heq => ?_
        obtain ⟨q,hq,hqd⟩ := hZc.exists_infDist_eq_dist hZne (config s)
        have h2 := nearest_aligned hq hqd
        have h3 : ‖config s - q‖ = R := by rw [← dist_eq_norm,← hqd,← heq]
        have h4 := hloc q.ofLp hq.1 (by rw [hgraph hq,hcard]) _ h2 h3.le
        have h5 := hres hq ((hedge s).trans (hv.trans_le h1))
        rw [h3] at h4
        have h6 := pow_le_pow_left₀ (by positivity) h4 2
        rw [mul_pow] at h6
        linarith
      refine mem_nhdsWithin.mpr ⟨{s | R < Metric.infDist (config s) (realizations d T)},
        isOpen_lt continuous_const hcont,hlt,fun u hu => ⟨hu.2,?_⟩⟩
      exact le_of_lt (show R < Metric.infDist (config u) (realizations d T) from hu.1)
    have h2 := basin_effective hn hd T hKc.isClosed Set.inter_subset_left ht (fun s hs => hmin hs) hint
      hpos (h1.trans (hfn.trans (by nlinarith [sq_nonneg ((n:ℝ)*δ)])))
    nlinarith
  obtain ⟨q,hq,hqd⟩ := hZc.exists_infDist_eq_dist hZne (config (slots x))
  have h2 := nearest_aligned hq hqd
  have h3 : ‖config (slots x) - q‖ < R := by rw [← dist_eq_norm,← hqd]; exact hclose
  have h4 := hloc q.ofLp hq.1 (by rw [hgraph hq,hcard]) _ h2 h3.le
  have h5 := hres hq ((hedge (slots x)).trans hval)
  have h6 : ‖residual q.ofLp (config (slots x) - q)‖ ≤ Real.sqrt f*δ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rwa [mul_pow,Real.sq_sqrt (Nat.cast_nonneg f)]
  have h7 : ‖config (slots x) - q‖ ≤ (Real.sqrt f*δ/a)^(1/e) := by
    rw [one_div,Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (by positivity) he,le_div_iff₀ ha,mul_comm]
    exact h4.trans h6
  have hs (i j) : dist (q i + p o) (q j + p o) = dist (q i) (q j) := by simp
  refine ⟨fun i => q i + p o,fun i j hij => by rw [hs]; exact hq.1 i j hij,?_,?_⟩
  · rw [← hgraph hq]; ext a; rw [mem_pairsL,mem_pairsL,hs]
  · refine le_trans (le_of_eq (congrArg norm ?_)) h7
    ext i k
    change p i k - (q i k + p o k) = (p i k - p o k) - q i k
    ring

#print axioms basin_graph
#print axioms basin_distance
end ContactProofs.PaperA
