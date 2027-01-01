/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.Last4

/-! # Rules for weights in dimension four

The weight of two points is their squared distance minus one. -/

open Finset
namespace ContactProofs.Enum
open Next

variable {n : ℕ}

/-- The weight. -/
noncomputable def wt (p : Fin n → E 4) (i j : Fin n) : ℝ := dist (p i) (p j) ^ 2 - 1

section
variable {p : Fin n → E 4}

theorem wt_comm (i j : Fin n) : wt p i j = wt p j i := by rw [wt, wt, dist_comm]
theorem wt_self (i : Fin n) : wt p i i = -1 := by simp [wt]
theorem wt_nonneg (hl : Layout p) {i j : Fin n} (h : i ≠ j) : 0 ≤ wt p i j := by
  have := hl.sep i j h
  unfold wt; nlinarith
theorem ne_of_wt {i j : Fin n} (h : wt p i j = 0) : i ≠ j := by
  rintro rfl; rw [wt_self] at h; norm_num at h

/-- Weights of the diagonals of a rhombus of contacts. -/
theorem quad {a b x y : Fin n} (h1 : wt p a x = 0) (h2 : wt p a y = 0) (h3 : wt p b x = 0)
    (h4 : wt p b y = 0) : wt p a b + wt p x y ≤ 2 := by
  unfold wt at *
  simp only [dist_eq_norm] at *
  have e1 : p a - p y = (p a - p x) - (p y - p x) := by abel
  have e2 : p b - p y = (p b - p x) - (p y - p x) := by abel
  have e3 : p a - p b = (p a - p x) - (p b - p x) := by abel
  have e4 : ‖p x - p y‖ = ‖p y - p x‖ := norm_sub_rev _ _
  rw [e1, norm_sub_sq_real] at h2
  rw [e2, norm_sub_sq_real] at h4
  rw [e3, e4, norm_sub_sq_real]
  have h := sq_nonneg ‖((p a - p x) + (p b - p x)) - (p y - p x)‖
  rw [norm_sub_sq_real, norm_add_sq_real, inner_add_left] at h
  linarith

/-- The dependence, in weights. -/
theorem rows (hl : Layout p) (y : Fin 6 → Fin n) (hy : Function.Injective y) :
    ∃ (f : Fin 6 → ℝ) (c : ℝ), (∃ i, f i ≠ 0) ∧ ∑ i, f i = 0 ∧
      ∀ x : Fin n, ∑ i, wt p x (y i) * f i = -c := by
  obtain ⟨f, c, h1, h2, h3⟩ := dependence hl y hy
  refine ⟨f, c, h1, h2, fun x => ?_⟩
  rw [← h3 x, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by unfold wt; ring

/-! ## Four common contacts of three points -/

theorem circle_aux (hl : Layout p) {t0 t1 t2 a b c d : Fin n}
    (ht : t0 ≠ t1 ∧ t0 ≠ t2 ∧ t1 ≠ t2)
    (hs : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
    (h0 : wt p t0 a = 0 ∧ wt p t0 b = 0 ∧ wt p t0 c = 0 ∧ wt p t0 d = 0)
    (h1 : wt p t1 a = 0 ∧ wt p t1 b = 0 ∧ wt p t1 c = 0 ∧ wt p t1 d = 0)
    (h2 : wt p t2 a = 0 ∧ wt p t2 b = 0 ∧ wt p t2 c = 0 ∧ wt p t2 d = 0)
    (hle : wt p t1 t2 ≤ wt p t0 t1) :
    ∃ f0 f1 f2 f3 : ℝ, (f0 ≠ 0 ∨ f1 ≠ 0 ∨ f2 ≠ 0 ∨ f3 ≠ 0) ∧ f0 + f1 + f2 + f3 = 0 ∧
      ∀ x, wt p x a * f0 + wt p x b * f1 + wt p x c * f2 + wt p x d * f3 = 0 := by
  have hinj : Function.Injective ![a, b, c, d, t1, t2] := by
    have k1 := ne_of_wt h1.1; have k2 := ne_of_wt h1.2.1; have k3 := ne_of_wt h1.2.2.1
    have k4 := ne_of_wt h1.2.2.2
    have l1 := ne_of_wt h2.1; have l2 := ne_of_wt h2.2.1; have l3 := ne_of_wt h2.2.2.1
    have l4 := ne_of_wt h2.2.2.2
    obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hs
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp at h; simp_all)
  obtain ⟨f, c', ⟨i, hi⟩, hsum, h⟩ := rows hl _ hinj
  have hh : ∀ x, wt p x a * f 0 + wt p x b * f 1 + wt p x c * f 2 + wt p x d * f 3 +
      wt p x t1 * f 4 + wt p x t2 * f 5 = -c' := fun x => by
    have := h x; rw [Fin.sum_univ_six] at this; exact this
  rw [Fin.sum_univ_six] at hsum
  have r0 := hh t0; have r1 := hh t1; have r2 := hh t2
  rw [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2] at r0
  rw [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, wt_self] at r1
  rw [h2.1, h2.2.1, h2.2.2.1, h2.2.2.2, wt_self, wt_comm t2 t1] at r2
  have n12 := wt_nonneg hl ht.2.2
  have n02 := wt_nonneg hl ht.2.1
  have g : f 4 = f 5 := by
    have : (1 + wt p t1 t2) * (f 4 - f 5) = 0 := by linear_combination r2 - r1
    have := (mul_eq_zero.1 this).resolve_left (by positivity)
    linarith
  have z : f 5 = 0 := by
    have : (1 - wt p t1 t2 + wt p t0 t1 + wt p t0 t2) * f 5 = 0 := by
      rw [g] at r0 r2; linear_combination r0 - r2
    exact (mul_eq_zero.1 this).resolve_left (by have : 0 < 1 - wt p t1 t2 + wt p t0 t1 + wt p t0 t2 := by linarith
                                                exact this.ne')
  rw [z] at g
  have zc : c' = 0 := by rw [g, z] at r1; linarith
  refine ⟨f 0, f 1, f 2, f 3, ?_, by linarith, fun x => ?_⟩
  · by_contra hc
    push Not at hc
    obtain ⟨a0, a1, a2, a3⟩ := hc
    refine hi ?_
    fin_cases i
    exacts [a0, a1, a2, a3, g, z]
  · have := hh x; rw [g, z, zc] at this; linarith

theorem circle (hl : Layout p) {t0 t1 t2 a b c d : Fin n}
    (ht : t0 ≠ t1 ∧ t0 ≠ t2 ∧ t1 ≠ t2)
    (hs : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
    (h0 : wt p t0 a = 0 ∧ wt p t0 b = 0 ∧ wt p t0 c = 0 ∧ wt p t0 d = 0)
    (h1 : wt p t1 a = 0 ∧ wt p t1 b = 0 ∧ wt p t1 c = 0 ∧ wt p t1 d = 0)
    (h2 : wt p t2 a = 0 ∧ wt p t2 b = 0 ∧ wt p t2 c = 0 ∧ wt p t2 d = 0) :
    ∃ f0 f1 f2 f3 : ℝ, (f0 ≠ 0 ∨ f1 ≠ 0 ∨ f2 ≠ 0 ∨ f3 ≠ 0) ∧ f0 + f1 + f2 + f3 = 0 ∧
      ∀ x, wt p x a * f0 + wt p x b * f1 + wt p x c * f2 + wt p x d * f3 = 0 := by
  rcases le_total (wt p t1 t2) (wt p t0 t1) with h | h
  · exact circle_aux hl ht hs h0 h1 h2 h
  · exact circle_aux hl (t0 := t2) (t1 := t1) (t2 := t0) ⟨ht.2.2.symm, ht.2.1.symm, ht.1.symm⟩ hs h2 h1 h0
      (by rw [wt_comm t1 t0, wt_comm t2 t1]; exact h)

/-- Both weights are heavy, or both are one and the other four pairs touch. -/
def Opt (a g b c d e : ℝ) : Prop :=
  (1 < a ∧ 1 < g) ∨ (a = 1 ∧ g = 1 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0)

theorem two_two {f0 f1 f2 f3 a b c d e g : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (p0 : 0 < f0) (p1 : 0 < f1) (p2 : f2 < 0) (p3 : f3 < 0)
    (r0 : f0 = a*f1 + b*f2 + c*f3) (r1 : f1 = a*f0 + d*f2 + e*f3)
    (r2 : f2 = b*f0 + d*f1 + g*f3) (r3 : f3 = c*f0 + e*f1 + g*f2) : Opt a g b c d e := by
  have s1 : (a - 1) * (f0 + f1) = b * -f2 + c * -f3 + d * -f2 + e * -f3 := by linear_combination -r0 - r1
  have s2 : (g - 1) * (-f2 + -f3) = b * f0 + d * f1 + c * f0 + e * f1 := by linear_combination r2 + r3
  have q2 : 0 < -f2 := by linarith
  have q3 : 0 < -f3 := by linarith
  have b2 := mul_nonneg hb q2.le; have c3 := mul_nonneg hc q3.le
  have d2 := mul_nonneg hd q2.le; have e3 := mul_nonneg he q3.le
  have b0 := mul_nonneg hb p0.le; have d1 := mul_nonneg hd p1.le
  have c0 := mul_nonneg hc p0.le; have e1 := mul_nonneg he p1.le
  by_cases hz : b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0
  · right
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hz
    refine ⟨?_, ?_, rfl, rfl, rfl, rfl⟩
    · have : (a - 1) * (f0 + f1) = 0 := by rw [s1]; ring
      have := (mul_eq_zero.1 this).resolve_right (by positivity); linarith
    · have : (g - 1) * (-f2 + -f3) = 0 := by rw [s2]; ring
      have := (mul_eq_zero.1 this).resolve_right (by positivity); linarith
  · left
    have hz : 0 < b ∨ 0 < c ∨ 0 < d ∨ 0 < e := by
      by_contra hcon; push Not at hcon
      exact hz ⟨by linarith, by linarith, by linarith, by linarith⟩
    have k1 : 0 < (a - 1) * (f0 + f1) := by
      rw [s1]
      rcases hz with h | h | h | h
      · have := mul_pos h q2; linarith
      · have := mul_pos h q3; linarith
      · have := mul_pos h q2; linarith
      · have := mul_pos h q3; linarith
    have k2 : 0 < (g - 1) * (-f2 + -f3) := by
      rw [s2]
      rcases hz with h | h | h | h
      · have := mul_pos h p0; linarith
      · have := mul_pos h p0; linarith
      · have := mul_pos h p1; linarith
      · have := mul_pos h p1; linarith
    have := pos_of_mul_pos_left k1 (by positivity : (0:ℝ) ≤ f0 + f1)
    have := pos_of_mul_pos_left k2 (by positivity : (0:ℝ) ≤ -f2 + -f3)
    constructor <;> linarith

theorem lone {r x y z a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : r = a*x + b*y + c*z) (hr : 0 < r) : 0 < x ∨ 0 < y ∨ 0 < z := by
  by_contra hcon; push Not at hcon
  have := mul_nonneg ha (neg_nonneg.2 hcon.1); have := mul_nonneg hb (neg_nonneg.2 hcon.2.1)
  have := mul_nonneg hc (neg_nonneg.2 hcon.2.2)
  linarith

theorem lone' {r x y z a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : r = a*x + b*y + c*z) (hr : r < 0) : x < 0 ∨ y < 0 ∨ z < 0 := by
  have := lone (x := -x) (y := -y) (z := -z) ha hb hc (r := -r) (by linarith) (by linarith)
  simpa using this

theorem split_pos {f0 f1 f2 f3 a b c d e g : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hg : 0 ≤ g) (h0 : 0 < f0) (hs : f0 + f1 + f2 + f3 = 0)
    (r0 : f0 = a*f1 + b*f2 + c*f3) (r1 : f1 = a*f0 + d*f2 + e*f3)
    (r2 : f2 = b*f0 + d*f1 + g*f3) (r3 : f3 = c*f0 + e*f1 + g*f2) :
    (f1 ≠ 0 ∧ f2 ≠ 0 ∧ f3 ≠ 0) ∧ (Opt a g b c d e ∨ Opt b e a c d g ∨ Opt c d a b e g) := by
  have L0 := lone ha hb hc r0 h0
  have L1 := fun h => lone' ha hd he r1 h
  have L2 := fun h => lone' hb hd hg r2 h
  have L3 := fun h => lone' hc he hg r3 h
  have nn : f1 < 0 ∨ f2 < 0 ∨ f3 < 0 := by
    by_contra hcon; push Not at hcon; linarith [hcon.1, hcon.2.1, hcon.2.2]
  rcases lt_trichotomy f1 0 with h1 | h1 | h1 <;> rcases lt_trichotomy f2 0 with h2 | h2 | h2 <;>
    rcases lt_trichotomy f3 0 with h3 | h3 | h3 <;>
    first
    | (exfalso; rcases L0 with h | h | h <;> linarith)
    | (exfalso; rcases L1 h1 with h | h | h <;> linarith)
    | (exfalso; rcases L2 h2 with h | h | h <;> linarith)
    | (exfalso; rcases L3 h3 with h | h | h <;> linarith)
    | (exfalso; rcases nn with h | h | h <;> linarith)
    | exact ⟨⟨h1.ne', h2.ne, h3.ne⟩, Or.inl (two_two hb hc hd he h0 h1 h2 h3 r0 r1 r2 r3)⟩
    | exact ⟨⟨h1.ne, h2.ne', h3.ne⟩, Or.inr (Or.inl (two_two ha hc hd hg h0 h2 h1 h3 (by linarith)
        (by linarith) (by linarith) (by linarith)))⟩
    | exact ⟨⟨h1.ne, h2.ne, h3.ne'⟩, Or.inr (Or.inr (two_two ha hb he hg h0 h3 h1 h2 (by linarith)
        (by linarith) (by linarith) (by linarith)))⟩

theorem split {f0 f1 f2 f3 a b c d e g : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hg : 0 ≤ g) (hf : f0 ≠ 0 ∨ f1 ≠ 0 ∨ f2 ≠ 0 ∨ f3 ≠ 0)
    (hs : f0 + f1 + f2 + f3 = 0)
    (r0 : f0 = a*f1 + b*f2 + c*f3) (r1 : f1 = a*f0 + d*f2 + e*f3)
    (r2 : f2 = b*f0 + d*f1 + g*f3) (r3 : f3 = c*f0 + e*f1 + g*f2) :
    f3 ≠ 0 ∧ (Opt a g b c d e ∨ Opt b e a c d g ∨ Opt c d a b e g) := by
  have h0 : f0 ≠ 0 := by
    rintro rfl
    have L1 := fun h => lone ha hd he r1 h
    have L2 := fun h => lone hb hd hg r2 h
    have L3 := fun h => lone hc he hg r3 h
    have M1 := fun h => lone' ha hd he r1 h
    have M2 := fun h => lone' hb hd hg r2 h
    have M3 := fun h => lone' hc he hg r3 h
    rcases lt_trichotomy f1 0 with h1 | h1 | h1 <;> rcases lt_trichotomy f2 0 with h2 | h2 | h2 <;>
      rcases lt_trichotomy f3 0 with h3 | h3 | h3 <;>
      first
      | linarith
      | (rcases hf with h | h | h | h <;> contradiction)
      | (rcases L1 h1 with h | h | h <;> linarith)
      | (rcases L2 h2 with h | h | h <;> linarith)
      | (rcases L3 h3 with h | h | h <;> linarith)
      | (rcases M1 h1 with h | h | h <;> linarith)
      | (rcases M2 h2 with h | h | h <;> linarith)
      | (rcases M3 h3 with h | h | h <;> linarith)
  rcases lt_or_gt_of_ne h0 with h | h
  · obtain ⟨h1, h2⟩ := split_pos (f0 := -f0) (f1 := -f1) (f2 := -f2) (f3 := -f3) ha hb hc hd he hg
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    exact ⟨neg_ne_zero.1 h1.2.2, h2⟩
  · obtain ⟨h1, h2⟩ := split_pos ha hb hc hd he hg h hs r0 r1 r2 r3
    exact ⟨h1.2.2, h2⟩

/-- Four common contacts of three points: one of the three splittings holds, and a further point
that touches three of them touches the fourth. -/
theorem block (hl : Layout p) {t0 t1 t2 a b c d : Fin n}
    (ht : t0 ≠ t1 ∧ t0 ≠ t2 ∧ t1 ≠ t2)
    (hs : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
    (h0 : wt p t0 a = 0 ∧ wt p t0 b = 0 ∧ wt p t0 c = 0 ∧ wt p t0 d = 0)
    (h1 : wt p t1 a = 0 ∧ wt p t1 b = 0 ∧ wt p t1 c = 0 ∧ wt p t1 d = 0)
    (h2 : wt p t2 a = 0 ∧ wt p t2 b = 0 ∧ wt p t2 c = 0 ∧ wt p t2 d = 0) :
    (∀ x, wt p x a = 0 → wt p x b = 0 → wt p x c = 0 → wt p x d = 0) ∧
    (Opt (wt p a b) (wt p c d) (wt p a c) (wt p a d) (wt p b c) (wt p b d) ∨
     Opt (wt p a c) (wt p b d) (wt p a b) (wt p a d) (wt p b c) (wt p c d) ∨
     Opt (wt p a d) (wt p b c) (wt p a b) (wt p a c) (wt p b d) (wt p c d)) := by
  obtain ⟨f0, f1, f2, f3, hf, hsum, h⟩ := circle hl ht hs h0 h1 h2
  have ra := h a; have rb := h b; have rc := h c; have rd := h d
  rw [wt_self] at ra rb rc rd
  rw [wt_comm b a] at rb
  rw [wt_comm c a, wt_comm c b] at rc
  rw [wt_comm d a, wt_comm d b, wt_comm d c] at rd
  obtain ⟨k, hopt⟩ := split (wt_nonneg hl hs.1) (wt_nonneg hl hs.2.1) (wt_nonneg hl hs.2.2.1)
    (wt_nonneg hl hs.2.2.2.1) (wt_nonneg hl hs.2.2.2.2.1) (wt_nonneg hl hs.2.2.2.2.2) hf hsum
    (by linarith) (by linarith) (by linarith) (by linarith)
  refine ⟨fun x h1 h2 h3 => ?_, hopt⟩
  have := h x
  rw [h1, h2, h3] at this
  exact (mul_eq_zero.1 (by linarith : wt p x d * f3 = 0)).resolve_right k

/-! ## Four common contacts of two touching points -/

theorem equal_terms {x a b c u v w : ℝ} (hx : x ≠ 0) (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (hw : 0 ≤ w ∧ w ≤ 1) (ha : a^2 ≤ x^2) (hb : b^2 ≤ x^2) (hc : c^2 ≤ x^2)
    (h : 3/2 * x = (u - 1/2)*a + (v - 1/2)*b + (w - 1/2)*c) :
    ((a = x ∧ u = 1) ∨ (a = -x ∧ u = 0)) ∧ ((b = x ∧ v = 1) ∨ (b = -x ∧ v = 0)) ∧
      ((c = x ∧ w = 1) ∨ (c = -x ∧ w = 0)) := by
  have hx2 : 0 < x^2 := by positivity
  have key : ∀ {a u : ℝ}, 0 ≤ u ∧ u ≤ 1 → a^2 ≤ x^2 → (u - 1/2)*a*x ≤ 1/2*x^2 := by
    intro a u hu ha
    have h1 : |u - 1/2| ≤ 1/2 := abs_le.2 ⟨by linarith, by linarith⟩
    have h2 : |a| ≤ |x| := sq_le_sq.1 ha
    calc (u - 1/2)*a*x ≤ |(u - 1/2)*a*x| := le_abs_self _
      _ = |u - 1/2| * |a| * |x| := by rw [abs_mul, abs_mul]
      _ ≤ 1/2 * |x| * |x| := by gcongr
      _ = 1/2*x^2 := by rw [mul_assoc, ← sq, sq_abs]
  have fin : ∀ {a u : ℝ}, 0 ≤ u ∧ u ≤ 1 → a^2 ≤ x^2 → (u - 1/2)*a*x = 1/2*x^2 →
      (a = x ∧ u = 1) ∨ (a = -x ∧ u = 0) := by
    intro a u hu ha he
    have e : (u - 1/2)*a = 1/2*x := mul_right_cancel₀ hx (by linear_combination he)
    have hsq : (u - 1/2)^2 * a^2 = 1/4*x^2 := by
      linear_combination ((u - 1/2)*a + 1/2*x) * e
    have h1 : (u - 1/2)^2 ≤ 1/4 := by nlinarith
    have h2 : (u - 1/2)^2 = 1/4 := by
      by_contra hc
      have hlt : (u - 1/2)^2 < 1/4 := lt_of_le_of_ne h1 hc
      nlinarith [mul_le_mul_of_nonneg_left ha (sq_nonneg (u - 1/2))]
    have : u * (u - 1) = 0 := by linear_combination h2
    rcases mul_eq_zero.1 this with h | h
    · right; rw [h] at e; exact ⟨by linarith, h⟩
    · left; have h : u = 1 := by linarith
      rw [h] at e; exact ⟨by linarith, h⟩
  have k1 := key hu ha; have k2 := key hv hb; have k3 := key hw hc
  have hh : (u - 1/2)*a*x + (v - 1/2)*b*x + (w - 1/2)*c*x = 3/2*x^2 := by linear_combination -x*h
  exact ⟨fin hu ha (by linarith), fin hv hb (by linarith), fin hw hc (by linarith)⟩

/-- If no pair is heavy, the four points have signs; weight one means equal signs. -/
theorem trace (hl : Layout p) {o u a b c d : Fin n} (hou : wt p o u = 0)
    (hs : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
    (ho : wt p o a = 0 ∧ wt p o b = 0 ∧ wt p o c = 0 ∧ wt p o d = 0)
    (hu : wt p u a = 0 ∧ wt p u b = 0 ∧ wt p u c = 0 ∧ wt p u d = 0)
    (hw : wt p a b ≤ 1 ∧ wt p a c ≤ 1 ∧ wt p a d ≤ 1 ∧ wt p b c ≤ 1 ∧ wt p b d ≤ 1 ∧ wt p c d ≤ 1) :
    ∃ f : Fin n → ℝ, ∀ i ∈ ({a, b, c, d} : Finset (Fin n)), f i ≠ 0 ∧
      ∀ j ∈ ({a, b, c, d} : Finset (Fin n)), i ≠ j →
        (f j = f i ∧ wt p i j = 1) ∨ (f j = -f i ∧ wt p i j = 0) := by
  have hinj : Function.Injective ![a, b, c, d, o, u] := by
    have k0 := ne_of_wt hou
    have k1 := ne_of_wt ho.1; have k2 := ne_of_wt ho.2.1; have k3 := ne_of_wt ho.2.2.1
    have k4 := ne_of_wt ho.2.2.2
    have l1 := ne_of_wt hu.1; have l2 := ne_of_wt hu.2.1; have l3 := ne_of_wt hu.2.2.1
    have l4 := ne_of_wt hu.2.2.2
    obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hs
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp at h; simp_all)
  obtain ⟨f, c', ⟨i, hi⟩, hsum, h⟩ := rows hl _ hinj
  have hh : ∀ x, wt p x a * f 0 + wt p x b * f 1 + wt p x c * f 2 + wt p x d * f 3 +
      wt p x o * f 4 + wt p x u * f 5 = -c' := fun x => by
    have := h x; rw [Fin.sum_univ_six] at this; exact this
  rw [Fin.sum_univ_six] at hsum
  have ro := hh o; have ru := hh u
  have ra := hh a; have rb := hh b; have rc := hh c; have rd := hh d
  rw [ho.1, ho.2.1, ho.2.2.1, ho.2.2.2, hou, wt_self] at ro
  rw [hu.1, hu.2.1, hu.2.2.1, hu.2.2.2, wt_comm u o, hou, wt_self] at ru
  rw [wt_self, wt_comm a o, wt_comm a u, ho.1, hu.1] at ra
  rw [wt_self, wt_comm b o, wt_comm b u, ho.2.1, hu.2.1, wt_comm b a] at rb
  rw [wt_self, wt_comm c o, wt_comm c u, ho.2.2.1, hu.2.2.1, wt_comm c a, wt_comm c b] at rc
  rw [wt_self, wt_comm d o, wt_comm d u, ho.2.2.2, hu.2.2.2, wt_comm d a, wt_comm d b, wt_comm d c] at rd
  have n1 := wt_nonneg hl hs.1; have n2 := wt_nonneg hl hs.2.1; have n3 := wt_nonneg hl hs.2.2.1
  have n4 := wt_nonneg hl hs.2.2.2.1; have n5 := wt_nonneg hl hs.2.2.2.2.1
  have n6 := wt_nonneg hl hs.2.2.2.2.2
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hw
  have f4 : f 4 = c' := by linarith
  have f5 : f 5 = c' := by linarith
  have ea : 3/2 * f 0 = (wt p a b - 1/2) * f 1 + (wt p a c - 1/2) * f 2 + (wt p a d - 1/2) * f 3 := by
    linear_combination 1/2 * hsum - ra - 1/2 * f4 - 1/2 * f5
  have eb : 3/2 * f 1 = (wt p a b - 1/2) * f 0 + (wt p b c - 1/2) * f 2 + (wt p b d - 1/2) * f 3 := by
    linear_combination 1/2 * hsum - rb - 1/2 * f4 - 1/2 * f5
  have ec : 3/2 * f 2 = (wt p a c - 1/2) * f 0 + (wt p b c - 1/2) * f 1 + (wt p c d - 1/2) * f 3 := by
    linear_combination 1/2 * hsum - rc - 1/2 * f4 - 1/2 * f5
  have ed : 3/2 * f 3 = (wt p a d - 1/2) * f 0 + (wt p b d - 1/2) * f 1 + (wt p c d - 1/2) * f 2 := by
    linear_combination 1/2 * hsum - rd - 1/2 * f4 - 1/2 * f5
  -- all four have the same square, which is positive
  have all : f 0 ≠ 0 ∧ f 1 ^ 2 = f 0 ^ 2 ∧ f 2 ^ 2 = f 0 ^ 2 ∧ f 3 ^ 2 = f 0 ^ 2 := by
    have sqs : ∀ {x y z w : ℝ}, ((y = x ∧ z = 1) ∨ (y = -x ∧ w = 0)) → y ^ 2 = x ^ 2 := by
      rintro x y z w (⟨rfl, -⟩ | ⟨rfl, -⟩) <;> ring
    have nz : ∀ {x y : ℝ}, x ≠ 0 → y ^ 2 = x ^ 2 → y ≠ 0 := fun hx h hy => by
      rw [hy] at h; exact hx (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
    have big : ∃ x, x ≠ 0 ∧ (x = f 0 ∨ x = f 1 ∨ x = f 2 ∨ x = f 3) := by
      by_contra hcon; push Not at hcon
      have a0 : f 0 = 0 := by by_contra h; exact (hcon _ h).1 rfl
      have a1 : f 1 = 0 := by by_contra h; exact (hcon _ h).2.1 rfl
      have a2 : f 2 = 0 := by by_contra h; exact (hcon _ h).2.2.1 rfl
      have a3 : f 3 = 0 := by by_contra h; exact (hcon _ h).2.2.2 rfl
      have a4 : f 4 = 0 := by linarith
      have a5 : f 5 = 0 := by linarith
      refine hi ?_
      fin_cases i
      exacts [a0, a1, a2, a3, a4, a5]
    obtain ⟨m, hm⟩ := Finite.exists_max fun k : Fin 4 => (![f 0, f 1, f 2, f 3] k) ^ 2
    have m0 := hm 0; have m1 := hm 1; have m2 := hm 2; have m3 := hm 3
    have hne : ∀ x, x ^ 2 = (![f 0, f 1, f 2, f 3] m) ^ 2 → x ≠ 0 := by
      intro x hx h0
      obtain ⟨y, hy, hh⟩ := big
      have : 0 < y ^ 2 := by positivity
      rw [h0] at hx
      change f 0 ^ 2 ≤ _ at m0; change f 1 ^ 2 ≤ _ at m1
      change f 2 ^ 2 ≤ _ at m2; change f 3 ^ 2 ≤ _ at m3
      rcases hh with rfl | rfl | rfl | rfl <;> linarith
    fin_cases m
    · have hx := hne (f 0) rfl
      replace m1 : f 1 ^ 2 ≤ f 0 ^ 2 := m1
      replace m2 : f 2 ^ 2 ≤ f 0 ^ 2 := m2
      replace m3 : f 3 ^ 2 ≤ f 0 ^ 2 := m3
      obtain ⟨h1, h2, h3⟩ := equal_terms hx ⟨n1, w1⟩ ⟨n2, w2⟩ ⟨n3, w3⟩ m1 m2 m3 ea
      exact ⟨hx, sqs h1, sqs h2, sqs h3⟩
    · have hx := hne (f 1) rfl
      replace m0 : f 0 ^ 2 ≤ f 1 ^ 2 := m0
      replace m2 : f 2 ^ 2 ≤ f 1 ^ 2 := m2
      replace m3 : f 3 ^ 2 ≤ f 1 ^ 2 := m3
      obtain ⟨h1, h2, h3⟩ := equal_terms hx ⟨n1, w1⟩ ⟨n4, w4⟩ ⟨n5, w5⟩ m0 m2 m3 eb
      have h1 := sqs h1; have h2 := sqs h2; have h3 := sqs h3
      exact ⟨nz hx h1, by linarith, by linarith, by linarith⟩
    · have hx := hne (f 2) rfl
      replace m0 : f 0 ^ 2 ≤ f 2 ^ 2 := m0
      replace m1 : f 1 ^ 2 ≤ f 2 ^ 2 := m1
      replace m3 : f 3 ^ 2 ≤ f 2 ^ 2 := m3
      obtain ⟨h1, h2, h3⟩ := equal_terms hx ⟨n2, w2⟩ ⟨n4, w4⟩ ⟨n6, w6⟩ m0 m1 m3 ec
      have h1 := sqs h1; have h2 := sqs h2; have h3 := sqs h3
      exact ⟨nz hx h1, by linarith, by linarith, by linarith⟩
    · have hx := hne (f 3) rfl
      replace m0 : f 0 ^ 2 ≤ f 3 ^ 2 := m0
      replace m1 : f 1 ^ 2 ≤ f 3 ^ 2 := m1
      replace m2 : f 2 ^ 2 ≤ f 3 ^ 2 := m2
      obtain ⟨h1, h2, h3⟩ := equal_terms hx ⟨n3, w3⟩ ⟨n5, w5⟩ ⟨n6, w6⟩ m0 m1 m2 ed
      have h1 := sqs h1; have h2 := sqs h2; have h3 := sqs h3
      exact ⟨nz hx h1, by linarith, by linarith, by linarith⟩
  obtain ⟨z0, q1, q2, q3⟩ := all
  have nz : ∀ {x y : ℝ}, x ≠ 0 → y ^ 2 = x ^ 2 → y ≠ 0 := fun hx h hy => by
    rw [hy] at h; exact hx (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
  obtain ⟨a1, a2, a3⟩ := equal_terms z0 ⟨n1, w1⟩ ⟨n2, w2⟩ ⟨n3, w3⟩ q1.le q2.le q3.le ea
  obtain ⟨b1, b2, b3⟩ := equal_terms (nz z0 q1) ⟨n1, w1⟩ ⟨n4, w4⟩ ⟨n5, w5⟩ q1.ge (by linarith) (by linarith) eb
  obtain ⟨c1, c2, c3⟩ := equal_terms (nz z0 q2) ⟨n2, w2⟩ ⟨n4, w4⟩ ⟨n6, w6⟩ q2.ge (by linarith) (by linarith) ec
  obtain ⟨d1, d2, d3⟩ := equal_terms (nz z0 q3) ⟨n3, w3⟩ ⟨n5, w5⟩ ⟨n6, w6⟩ q3.ge (by linarith) (by linarith) ed
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hs
  let F : Fin n → ℝ := fun x => if x = a then f 0 else if x = b then f 1 else if x = c then f 2 else f 3
  have Fa : F a = f 0 := by simp [F]
  have Fb : F b = f 1 := by simp [F, s1.symm]
  have Fc : F c = f 2 := by simp [F, s2.symm, s4.symm]
  have Fd : F d = f 3 := by simp [F, s3.symm, s5.symm, s6.symm]
  refine ⟨F, fun i hi => ?_⟩
  simp only [mem_insert, mem_singleton] at hi
  refine ⟨?_, fun j hj hij => ?_⟩
  · rcases hi with rfl | rfl | rfl | rfl
    · rw [Fa]; exact z0
    · rw [Fb]; exact nz z0 q1
    · rw [Fc]; exact nz z0 q2
    · rw [Fd]; exact nz z0 q3
  · simp only [mem_insert, mem_singleton] at hj
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hij
      | (simp only [Fa, Fb, Fc, Fd]; first
          | assumption
          | (rw [wt_comm]; assumption))

end
end ContactProofs.Enum
