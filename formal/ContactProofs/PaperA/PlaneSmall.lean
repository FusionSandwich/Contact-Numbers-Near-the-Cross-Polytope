/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Values.Plane
import ContactProofs.Values.Checker

/-! # Six, seven and eight points in the plane

A generic basis `p,q` at sixty degrees gives six linear forms `p, q, q-p, -p, -q, p-q`.
Two contacts of one point never lie in the same of the six sectors cut out by the signs,
so a maximizer of one form has at most three contacts, and a maximizer of two consecutive
forms has at most two. If every point has at least three contacts then the six maximizers
are different. -/

open Finset Classical
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA.PlaneSmall

/-- Coordinates `p,q` of a point for the direction `(1,t)`. -/
def P (t : ℝ) (x : E 2) : ℝ := x 0 + t * x 1
def Q (t : ℝ) (x : E 2) : ℝ := (x 0 + t * x 1) / 2 + √3 / 2 * (x 1 - t * x 0)

lemma dist_sq (x y : E 2) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]

lemma form (t : ℝ) (x y : E 2) :
    4 * ((P t x - P t y) ^ 2 - (P t x - P t y) * (Q t x - Q t y) + (Q t x - Q t y) ^ 2) =
      3 * (1 + t ^ 2) * dist x y ^ 2 := by
  have h : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [dist_sq]; simp only [P, Q]; ring_nf; rw [h]; ring

/-- Two vectors `a e + b f`, `c e + d f` in one open sector are closer than their length. -/
lemma sector {a b c d m : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h1 : a ^ 2 + a * b + b ^ 2 = m) (h2 : c ^ 2 + c * d + d ^ 2 = m) :
    (a - c) ^ 2 + (a - c) * (b - d) + (b - d) ^ 2 < m := by
  rcases le_total a c with h | h <;> rcases le_total b d with k | k
  · nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 k), mul_pos ha hb, mul_pos ha hc,
      mul_pos hb hd, mul_pos ha hd, mul_pos hb hc]
  · nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 k), mul_pos ha hb, mul_pos ha hc,
      mul_pos hb hd, mul_pos ha hd, mul_pos hb hc, mul_pos hc hd]
  · nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 k), mul_pos ha hb, mul_pos ha hc,
      mul_pos hb hd, mul_pos ha hd, mul_pos hb hc, mul_pos hc hd]
  · nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 k), mul_pos ha hb, mul_pos ha hc,
      mul_pos hb hd, mul_pos ha hd, mul_pos hb hc]

/-- The sector of a vector with coordinates `p,q`. -/
def sec (p q : ℝ) : Fin 6 :=
  if 0 < p then (if q < 0 then 5 else if q < p then 0 else 1)
  else if 0 < q then 2 else if p < q then 3 else 4

def Generic (t : ℝ) (X : Finset (E 2)) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → P t x ≠ P t y ∧ Q t x ≠ Q t y ∧ Q t x - P t x ≠ Q t y - P t y

lemma sec_inj {t : ℝ} {X : Finset (E 2)} (hs : Separated X) (hg : Generic t X) {x : E 2}
    (hx : x ∈ X) : Set.InjOn (fun y => sec (P t y - P t x) (Q t y - Q t x))
      (X.filter fun y => dist x y = 1) := by
  intro y hy z hz h
  by_contra hne
  beta_reduce at h
  simp only [coe_filter, Set.mem_setOf_eq] at hy hz
  have hyx : y ≠ x := by rintro rfl; simp at hy
  have hzx : z ≠ x := by rintro rfl; simp at hz
  obtain ⟨a1,a2,a3⟩ := hg y hy.1 x hx hyx
  obtain ⟨b1,b2,b3⟩ := hg z hz.1 x hx hzx
  have f1 := form t y x
  have f2 := form t z x
  have f3 := form t y z
  rw [dist_comm y x, hy.2] at f1
  rw [dist_comm z x, hz.2] at f2
  have hd : 1 ≤ dist y z := hs hy.1 hz.1 hne
  have f3' : 3 * (1 + t ^ 2) ≤ 4 * ((P t y - P t z) ^ 2 - (P t y - P t z) * (Q t y - Q t z) +
      (Q t y - Q t z) ^ 2) := by
    rw [f3]; exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hd)
  generalize P t y = py at *; generalize Q t y = qy at *; generalize P t z = pz at *
  generalize Q t z = qz at *; generalize P t x = px at *; generalize Q t x = qx at *
  have e1 : py - pz = (py - px) - (pz - px) := by ring
  have e2 : qy - qz = (qy - qx) - (qz - qx) := by ring
  rw [e1, e2] at f3'
  have c1 : py - px ≠ 0 := sub_ne_zero.2 a1
  have c2 : qy - qx ≠ 0 := sub_ne_zero.2 a2
  have c3 : qy - qx ≠ py - px := fun h => a3 (by linarith)
  have d1 : pz - px ≠ 0 := sub_ne_zero.2 b1
  have d2 : qz - qx ≠ 0 := sub_ne_zero.2 b2
  have d3 : qz - qx ≠ pz - px := fun h => b3 (by linarith)
  generalize py - px = p at *; generalize qy - qx = q at *
  generalize pz - px = r at *; generalize qz - qx = s at *
  clear a1 a2 a3 b1 b2 b3 e1 e2 f3 hd hy hz hyx hzx hne
  set m := 3 * (1 + t ^ 2) / 4 with hm
  simp only [sec] at h
  have key : ∀ {a b c d : ℝ}, 0 < a → 0 < b → 0 < c → 0 < d →
      a ^ 2 + a * b + b ^ 2 = m → c ^ 2 + c * d + d ^ 2 = m →
      m ≤ (a - c) ^ 2 + (a - c) * (b - d) + (b - d) ^ 2 → False :=
    fun h1 h2 h3 h4 h5 h6 h7 => absurd (sector h1 h2 h3 h4 h5 h6) (not_lt.2 h7)
  rcases lt_or_gt_of_ne c1 with c1 | c1 <;> rcases lt_or_gt_of_ne c2 with c2 | c2 <;>
  rcases lt_or_gt_of_ne c3 with c3 | c3 <;> rcases lt_or_gt_of_ne d1 with d1 | d1 <;>
  rcases lt_or_gt_of_ne d2 with d2 | d2 <;> rcases lt_or_gt_of_ne d3 with d3 | d3 <;>
  first
    | (exfalso; linarith)
    | (exfalso; simp [c1,c2,c3,d1,d2,d3,c1.not_gt,c2.not_gt,c3.not_gt,d1.not_gt,d2.not_gt,
        d3.not_gt] at h; done)
    | exact key (a := q) (b := p - q) (c := s) (d := r - s) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    | exact key (a := p) (b := q - p) (c := r) (d := s - r) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    | exact key (a := q) (b := -p) (c := s) (d := -r) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    | exact key (a := -q) (b := q - p) (c := -s) (d := s - r) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    | exact key (a := -p) (b := p - q) (c := -r) (d := r - s) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    | exact key (a := p) (b := -q) (c := r) (d := -s) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

/-- Contacts of `x` are counted by the sectors they can lie in. -/
lemma degree_le {t : ℝ} {X : Finset (E 2)} (hs : Separated X) (hg : Generic t X) {x : E 2}
    (hx : x ∈ X) (S : Finset (Fin 6))
    (h : ∀ y ∈ X, dist x y = 1 → sec (P t y - P t x) (Q t y - Q t x) ∈ S) :
    degree X x ≤ S.card :=
  card_le_card_of_injOn _ (by intro y hy; simp only [coe_filter, Set.mem_setOf_eq] at hy
                              exact h y hy.1 hy.2) (sec_inj hs hg hx)

lemma degree_six {t : ℝ} {X : Finset (E 2)} (hs : Separated X) (hg : Generic t X) {x : E 2}
    (hx : x ∈ X) : degree X x ≤ 6 := by
  simpa using degree_le hs hg hx univ (by simp)

/-- The six forms. -/
def form6 (t : ℝ) (k : Fin 6) (x : E 2) : ℝ :=
  ![P t x, Q t x, Q t x - P t x, -P t x, -Q t x, P t x - Q t x] k

def Top (t : ℝ) (X : Finset (E 2)) (k : Fin 6) (x : E 2) : Prop :=
  ∀ y ∈ X, form6 t k y ≤ form6 t k x

lemma exists_generic (X : Finset (E 2)) : ∃ t, Generic t X := by
  have hfin : (⋃ z ∈ (X ×ˢ X).filter (fun z => z.1 ≠ z.2),
      {t : ℝ | P t z.1 = P t z.2 ∨ Q t z.1 = Q t z.2 ∨
        Q t z.1 - P t z.1 = Q t z.2 - P t z.2}).Finite := by
    refine Set.Finite.biUnion (finite_toSet _) fun z hz => ?_
    replace hz : (z.1 ∈ X ∧ z.2 ∈ X) ∧ z.1 ≠ z.2 := by simpa using mem_coe.1 hz
    have hne : z.1 - z.2 ≠ 0 := sub_ne_zero.2 hz.2
    set a := z.1 0 - z.2 0 with ha
    set b := z.1 1 - z.2 1 with hb
    have hab : a ^ 2 + b ^ 2 ≠ 0 := by
      intro h
      have : dist z.1 z.2 ^ 2 = 0 := by rw [dist_sq]; exact h
      exact hz.2 (dist_eq_zero.1 (by simpa using this))
    have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have lin : ∀ u v : ℝ, u ^ 2 + v ^ 2 ≠ 0 → {t : ℝ | u + t * v = 0}.Finite := by
      intro u v huv
      refine Set.Subsingleton.finite fun s hs t ht => ?_
      replace hs : u + s * v = 0 := hs; replace ht : u + t * v = 0 := ht
      have hv : v ≠ 0 := by
        rintro rfl; apply huv; have : u = 0 := by linarith
        simp [this]
      exact mul_right_cancel₀ hv (by linarith)
    refine ((lin a b hab).union ((lin (a / 2 + √3 / 2 * b) (b / 2 - √3 / 2 * a) ?_).union
      (lin (-a / 2 + √3 / 2 * b) (-b / 2 - √3 / 2 * a) ?_))).subset ?_
    · intro h; apply hab; nlinarith
    · intro h; apply hab; nlinarith
    · rintro t (h | h | h)
      · left; simp only [P] at h; simp only [Set.mem_setOf_eq]; linarith
      · right; left; simp only [Q] at h; simp only [Set.mem_setOf_eq]; linarith
      · right; right; simp only [P, Q] at h; simp only [Set.mem_setOf_eq]; linarith
  obtain ⟨t, ht⟩ := hfin.infinite_compl.nonempty
  refine ⟨t, fun x hx y hy hxy => ?_⟩
  simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at ht
  have := ht (x,y) (by simp [hx,hy,hxy])
  exact ⟨fun h => this (Or.inl h), fun h => this (Or.inr (Or.inl h)),
    fun h => this (Or.inr (Or.inr h))⟩

/-- A top point has at most three contacts, and at most two for consecutive forms. -/
lemma top_three {t : ℝ} {X : Finset (E 2)} (hs : Separated X) (hg : Generic t X) {x : E 2}
    (hx : x ∈ X) (k : Fin 6) (hk : Top t X k x) : degree X x ≤ 3 := by
  have go : ∀ S : Finset (Fin 6), S.card = 3 →
      (∀ y ∈ X, dist x y = 1 → sec (P t y - P t x) (Q t y - Q t x) ∈ S) → degree X x ≤ 3 :=
    fun S hS h => (degree_le hs hg hx S h).trans_eq hS
  have ne : ∀ y ∈ X, dist x y = 1 → P t y ≠ P t x ∧ Q t y ≠ Q t x ∧ Q t y - P t y ≠ Q t x - P t x :=
    fun y hy hd => hg y hy x hx (by rintro rfl; simp at hd)
  fin_cases k <;>
  [apply go {2,3,4} (by decide); apply go {3,4,5} (by decide); apply go {4,5,0} (by decide);
   apply go {5,0,1} (by decide); apply go {0,1,2} (by decide); apply go {1,2,3} (by decide)] <;>
  · intro y hy hd
    have h := hk y hy
    obtain ⟨a,b,c⟩ := ne y hy hd
    simp [form6] at h
    simp only [sec]
    split_ifs <;> first | (simp; done) | (exfalso; grind)

lemma top_two {t : ℝ} {X : Finset (E 2)} (hs : Separated X) (hg : Generic t X) {x : E 2}
    (hx : x ∈ X) (k : Fin 6) (hk : Top t X k x) (hk' : Top t X (k + 1) x) :
    degree X x ≤ 2 := by
  have go : ∀ S : Finset (Fin 6), S.card = 2 →
      (∀ y ∈ X, dist x y = 1 → sec (P t y - P t x) (Q t y - Q t x) ∈ S) → degree X x ≤ 2 :=
    fun S hS h => (degree_le hs hg hx S h).trans_eq hS
  have ne : ∀ y ∈ X, dist x y = 1 → P t y ≠ P t x ∧ Q t y ≠ Q t x ∧ Q t y - P t y ≠ Q t x - P t x :=
    fun y hy hd => hg y hy x hx (by rintro rfl; simp at hd)
  fin_cases k <;>
  [apply go {3,4} (by decide); apply go {4,5} (by decide); apply go {5,0} (by decide);
   apply go {0,1} (by decide); apply go {1,2} (by decide); apply go {2,3} (by decide)] <;>
  · intro y hy hd
    have h := hk y hy
    have h' := hk' y hy
    obtain ⟨a,b,c⟩ := ne y hy hd
    simp [form6] at h h'
    simp only [sec]
    split_ifs <;> first | (simp; done) | (exfalso; grind)

/-- If every point has three contacts then six points have exactly three. -/
theorem six_low {X : Finset (E 2)} (hs : Separated X) (hn : 2 ≤ X.card)
    (hd : ∀ x ∈ X, 3 ≤ degree X x) :
    (∀ x ∈ X, degree X x ≤ 6) ∧ ∃ S ⊆ X, S.card = 6 ∧ ∀ x ∈ S, degree X x = 3 := by
  obtain ⟨t, hg⟩ := exists_generic X
  have hX : X.Nonempty := card_pos.1 (by omega)
  choose f hf ht using fun k : Fin 6 => X.exists_max_image (form6 t k) hX
  have ht : ∀ k, Top t X k (f k) := ht
  have step : ∀ k, ∀ x ∈ X, Top t X k x → ¬ Top t X (k + 1) x := fun k x hx h h' => by
    have := top_two hs hg hx k h h'
    have := hd x hx
    omega
  have two : ∀ k, ∀ x ∈ X, Top t X k x → ¬ Top t X (k + 2) x := fun k x hx h h' => by
    apply step k x hx h
    intro y hy
    have a := h y hy; have b := h' y hy
    fin_cases k <;> simp [form6] at a b ⊢ <;> linarith
  have opp : ∀ k, ∀ x ∈ X, Top t X k x → ¬ Top t X (k + 3) x := fun k x hx h h' => by
    obtain ⟨y, hy, hyx⟩ := (one_lt_card_iff_nontrivial.1 (by omega : 1 < X.card)).exists_ne x
    have a := h y hy; have b := h' y hy
    obtain ⟨c1,c2,c3⟩ := hg y hy x hx hyx
    fin_cases k <;> simp [form6] at a b <;> grind
  have inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have a := ht i; have b := ht j
    rw [← hij] at b
    have m := hf i
    have : j = i + 1 ∨ j = i + 2 ∨ j = i + 3 ∨ i = j + 1 ∨ i = j + 2 := by
      have H : ∀ i j : Fin 6, i ≠ j →
          (j = i + 1 ∨ j = i + 2 ∨ j = i + 3 ∨ i = j + 1 ∨ i = j + 2) := by decide
      exact H i j hne
    rcases this with h | h | h | h | h <;> subst h
    · exact step _ _ m a b
    · exact two _ _ m a b
    · exact opp _ _ m a b
    · exact step _ _ m b a
    · exact two _ _ m b a
  refine ⟨fun x hx => degree_six hs hg hx, univ.image f, ?_, ?_, ?_⟩
  · intro x hx; obtain ⟨k, -, rfl⟩ := mem_image.1 hx; exact hf k
  · rw [card_image_of_injective _ inj]; simp
  · intro x hx; obtain ⟨k, -, rfl⟩ := mem_image.1 hx
    exact le_antisymm (top_three hs hg (hf k) k (ht k)) (hd _ (hf k))

/-- Two points have at most two common contacts in the plane. -/
lemma common_two (X : Finset (E 2)) {x y : E 2} (h : x ≠ y) :
    ((X.filter fun z => dist x z = 1) ∩ X.filter fun z => dist y z = 1).card ≤ 2 := by
  by_contra hc
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := two_lt_card.1 (not_le.1 hc)
  simp only [mem_inter, mem_filter] at ha hb hc
  have := EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) h hab
    (p := c) (r₁ := 1) (r₂ := 1) (by rw [dist_comm]; exact ha.1.2) (by rw [dist_comm]; exact hb.1.2)
    (by rw [dist_comm]; exact hc.1.2) (by rw [dist_comm]; exact ha.2.2)
    (by rw [dist_comm]; exact hb.2.2) (by rw [dist_comm]; exact hc.2.2)
  rcases this with h | h
  · exact hac h.symm
  · exact hbc h.symm

/-- With every degree at least three there are at most nine, twelve and fourteen contacts. -/
theorem heavy_bound {X : Finset (E 2)} (hs : Separated X) (hn : 6 ≤ X.card)
    (hd : ∀ x ∈ X, 3 ≤ degree X x) : contacts X + 9 ≤ 3 * X.card ∧
      (X.card = 8 → contacts X ≤ 14) := by
  obtain ⟨h6, S, hS, hc, h3⟩ := six_low hs (by omega) hd
  have hsum := Values.handshake X
  rw [← sum_sdiff hS, sum_congr rfl h3, sum_const, hc, smul_eq_mul] at hsum
  have hT : (X \ S).card = X.card - 6 := by rw [card_sdiff_of_subset hS, hc]
  have hle : ∑ x ∈ X \ S, degree X x ≤ (X \ S).card * 6 := by
    refine (sum_le_card_nsmul _ _ 6 fun x hx => h6 x (mem_sdiff.1 hx).1)
  refine ⟨by omega, fun h8 => ?_⟩
  by_contra hcon
  rw [h8] at hT
  obtain ⟨a,b,hab,he⟩ := card_eq_two.1 hT
  have ha : a ∈ X := (mem_sdiff.1 (he ▸ mem_insert_self a {b} : a ∈ X \ S)).1
  have hb : b ∈ X := (mem_sdiff.1 (he ▸ by simp : b ∈ X \ S)).1
  rw [he, sum_pair hab] at hsum
  have := h6 a ha; have := h6 b hb
  have ca : (X.filter fun z => dist a z = 1).card = 6 := by change degree X a = 6; omega
  have cb : (X.filter fun z => dist b z = 1).card = 6 := by change degree X b = 6; omega
  have hu := card_union_add_card_inter (X.filter fun z => dist a z = 1)
    (X.filter fun z => dist b z = 1)
  have hle : ((X.filter fun z => dist a z = 1) ∪ X.filter fun z => dist b z = 1).card ≤ 8 :=
    h8 ▸ card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have := common_two X hab
  omega

/-- Deleting a point with at most two contacts, or the bound above. -/
theorem upper {n U V : ℕ} (hn : 6 ≤ n) (hU : ∀ e ∈ contactCounts 2 (n - 1), e ≤ U)
    (h1 : U + 2 ≤ V) (h2 : 3 * n ≤ V + 9 ∨ n = 8 ∧ 14 ≤ V) : ∀ e ∈ contactCounts 2 n, e ≤ V := by
  rintro e ⟨X, hX, hs, rfl⟩
  by_cases h : ∀ x ∈ X, 3 ≤ degree X x
  · have := heavy_bound hs (by omega) h
    rcases h2 with h2 | h2
    · omega
    · have := this.2 (by omega); omega
  · push Not at h
    obtain ⟨x, hx, hd⟩ := h
    have a := hU _ ⟨X.erase x, by rw [card_erase_of_mem hx, hX],
      Values.sep_sub hs (erase_subset _ _), rfl⟩
    have := Values.edge_remove hx
    omega

theorem plane_six : IsMaxContacts 2 (2*2+2) 9 := by
  refine ⟨Values.Cert.sound ⟨[1,3], 2, [[(0,0),(0,0)],[(2,0),(0,0)],[(1,0),(0,1)],
    [(3,0),(0,1)],[(4,0),(0,0)],[(2,0),(0,2)]]⟩ 2 6 9 (by decide +kernel), ?_⟩
  exact upper (U := 7) (by decide) (fun _ h => Values.stripPlane_proof.2 h) (by decide) (by decide)

theorem plane_seven : IsMaxContacts 2 (2*2+3) 12 := by
  refine ⟨Values.Cert.sound ⟨[1,3], 2, [[(0,0),(0,0)],[(2,0),(0,0)],[(1,0),(0,1)],
    [(3,0),(0,1)],[(4,0),(0,0)],[(1,0),(0,-1)],[(3,0),(0,-1)]]⟩ 2 7 12 (by decide +kernel), ?_⟩
  exact upper (U := 9) (by decide) (fun _ h => plane_six.2 h) (by decide) (by decide)

theorem plane_eight : IsMaxContacts 2 (2*2+4) 14 := by
  refine ⟨Values.Cert.sound ⟨[1,3], 2, [[(0,0),(0,0)],[(2,0),(0,0)],[(1,0),(0,1)],
    [(3,0),(0,1)],[(4,0),(0,0)],[(1,0),(0,-1)],[(3,0),(0,-1)],[(2,0),(0,2)]]⟩ 2 8 14
    (by decide +kernel), ?_⟩
  exact upper (U := 12) (by decide) (fun _ h => plane_seven.2 h) (by decide) (by decide)

#print axioms plane_eight

end ContactProofs.PaperA.PlaneSmall
