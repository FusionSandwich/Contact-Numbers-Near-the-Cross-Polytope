/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FourSpeeds

/-! # Four additions with one free entry each: all positions -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA.Speeds
namespace Quad

variable {d : ℕ} (q : Quad d)

theorem others : ∀ m : Fin 4, ∃ i j k : Fin 4, i ≠ m ∧ j ≠ m ∧ k ≠ m ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    ∀ l, l = m ∨ l = i ∨ l = j ∨ l = k := by decide

theorem complement : ∀ i j : Fin 4, i ≠ j → ∃ k l : Fin 4, k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧ k ≠ l ∧
    ∀ m, m = i ∨ m = j ∨ m = k ∨ m = l := by decide

theorem common_window (hd : 8 ≤ d) (i j : Fin 4) :
    2*Real.sqrt (d+1) - 1 < q.R i + q.R j - q.b i * q.b j ∧
      q.R i + q.R j - q.b i * q.b j < 2*Real.sqrt (d+1) + 1 := by
  have h3 : (8:ℝ) ≤ d := by exact_mod_cast hd
  set r := Real.sqrt (d+1)
  have hr : 1 < r := Real.lt_sqrt_of_sq_lt (by linarith)
  have hr2 : r ^ 2 = d+1 := Real.sq_sqrt (by linarith)
  have key : ∀ i, r - (1 - q.b i ^ 2)/2 < q.R i ∧ q.R i < r := by
    intro i
    have h1 : q.R i ^ 2 = d + q.b i ^ 2 := q.rad i
    have h2 := q.big hd i
    have h4 : -1 < q.b i := q.lo i
    have h5 : q.b i < 1 := q.hi i
    have h6 : 0 < 1 - q.b i ^ 2 := by nlinarith
    constructor <;> by_contra! h <;> nlinarith
  obtain ⟨a1,a2⟩ := key i
  obtain ⟨b1,b2⟩ := key j
  have h4 : -1 < q.b i := q.lo i
  have h5 : q.b i < 1 := q.hi i
  have h4' : -1 < q.b j := q.lo j
  have h5' : q.b j < 1 := q.hi j
  constructor <;> nlinarith [sq_nonneg (q.b i - q.b j)]

section same
variable (hd : 8 ≤ d) (he : ∀ i j, q.e i = q.e j)
include hd he

theorem equal_sums {i j k l : Fin 4} (hij : i ≠ j) (hkl : k ≠ l) :
    q.R i + q.R j - q.b i * q.b j = q.R k + q.R l - q.b k * q.b l := by
  obtain ⟨h,h1⟩ := q.same_eq hij (he i j)
  obtain ⟨h',h2⟩ := q.same_eq hkl (he k l)
  have w1 := q.common_window hd i j
  have w2 := q.common_window hd k l
  have := even_small (x := (q.R i + q.R j - q.b i * q.b j) - (q.R k + q.R l - q.b k * q.b l))
    (m := (h':ℤ) - h) (by push_cast; linarith) (by linarith) (by linarith)
  linarith

theorem third {i j k : Fin 4} (hik : i ≠ k) (hjk : j ≠ k) (hb : q.b i ≠ q.b j) :
    q.b k * (q.R i + q.R j) = q.b i + q.b j := by
  have h1 := q.equal_sums hd he hik hjk
  have h2 : q.R i ^ 2 = d + q.b i ^ 2 := q.rad i
  have h3 : q.R j ^ 2 = d + q.b j ^ 2 := q.rad j
  refine mul_left_cancel₀ (sub_ne_zero.mpr hb) ?_
  linear_combination -(q.R i + q.R j) * h1 + h2 - h3

theorem common_value : ∃ m c, ∀ i, i ≠ m → q.b i = c := by
  by_cases h : ∀ i, q.b i = q.b 0
  · exact ⟨0,q.b 0,fun i _ => h i⟩
  push Not at h
  obtain ⟨i,hi⟩ := h
  have hij : i ≠ 0 := fun h0 => hi (by rw [h0])
  obtain ⟨k,l,hk1,hk2,hl1,hl2,hkl,hall⟩ := complement i 0 hij
  have h1 := q.third hd he hk1.symm hk2.symm hi
  have h2 := q.third hd he hl1.symm hl2.symm hi
  have p0 := q.pos i
  have p1 := q.pos 0
  have p2 := q.pos k
  have hc : q.b k = q.b l := mul_right_cancel₀ (by linarith : q.R i + q.R 0 ≠ 0) (h1.trans h2.symm)
  by_cases hik : q.b i = q.b k
  · refine ⟨0,q.b i,fun m hm => ?_⟩
    rcases hall m with rfl | rfl | rfl | rfl
    · rfl
    · exact absurd rfl hm
    · exact hik.symm
    · rw [← hc, hik]
  · have h3 := q.third hd he hij hk2 hik
    have h4 := q.third hd he hl1.symm hkl hik
    have h5 : q.b 0 = q.b l := mul_right_cancel₀ (by linarith : q.R i + q.R k ≠ 0) (h3.trans h4.symm)
    refine ⟨i,q.b l,fun m hm => ?_⟩
    rcases hall m with rfl | rfl | rfl | rfl
    · exact absurd rfl hm
    · exact h5
    · exact hc
    · rfl

theorem all_same (hβ : ∃ i, q.β i ≠ 0) : ∀ i, q.b i = 0 := by
  obtain ⟨m,c,hc⟩ := q.common_value hd he
  obtain ⟨i,j,k,him,hjm,hkm,hij,hik,hjk,hall⟩ := others m
  have hi := hc i him
  have hj := hc j hjm
  have hk := hc k hkm
  have ri := q.big hd i
  have rj := q.big hd j
  have rm := q.big hd m
  by_cases h0 : c = 0
  · subst h0
    have hm : q.b m = 0 := by
      by_contra hx
      have := q.third hd he hkm.symm hik (i := m) (j := i) (by rw [hi]; exact hx)
      rw [hk, hi] at this
      exact hx (by linarith)
    intro l
    rcases hall l with rfl | rfl | rfl | rfl <;> assumption
  exfalso
  have speed' : ∀ x y, x ≠ y → q.β x * (q.b y - q.b x / q.R x) + q.β y * (q.b x - q.b y / q.R y) = 0 := by
    intro x y hxy
    have h := q.speed x y hxy
    have a1 : q.v y (q.e x) = q.b y := by rw [he x y]; rfl
    have a2 : q.v x (q.e y) = q.b x := by rw [he y x]; rfl
    rw [a1, a2] at h
    exact h
  have hR : ∀ x y, x ≠ m → y ≠ m → q.R x = q.R y := by
    intro x y hx hy
    have h2 : q.R x ^ 2 = d + q.b x ^ 2 := q.rad x
    have h3 : q.R y ^ 2 = d + q.b y ^ 2 := q.rad y
    rw [hc x hx] at h2
    rw [hc y hy] at h3
    exact (pow_left_inj₀ (q.pos x).le (q.pos y).le two_ne_zero).mp (h2.trans h3.symm)
  have hne : c - c / q.R i ≠ 0 := by
    intro h
    have : q.R i ≠ 0 := by linarith
    field_simp at h
    have h5 : c * (q.R i - 1) = 0 := by linarith
    rcases mul_eq_zero.mp h5 with h6 | h6
    · exact h0 h6
    · linarith
  have hsum : ∀ x y, x ≠ m → y ≠ m → x ≠ y → q.β x + q.β y = 0 := by
    intro x y hx hy hxy
    have h := speed' x y hxy
    rw [hc x hx, hc y hy, hR x i hx him, hR y i hy him] at h
    refine (mul_eq_zero.mp ?_).resolve_right hne
    linarith
  have s1 := hsum i j him hjm hij
  have s2 := hsum i k him hkm hik
  have s3 := hsum j k hjm hkm hjk
  have zi : q.β i = 0 := by linarith
  have zj : q.β j = 0 := by linarith
  have zk : q.β k = 0 := by linarith
  have zm : q.β m = 0 := by
    have h := speed' m i him.symm
    rw [zi, zero_mul, add_zero, hi] at h
    refine (mul_eq_zero.mp h).resolve_right fun hx => ?_
    have hm : c * q.R m = q.b m := by
      have : q.R m ≠ 0 := by linarith
      field_simp at hx
      linarith
    by_cases hb : q.b m = c
    · rw [hb] at hm
      have : c * (q.R m - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h6 | h6
      · exact h0 h6
      · linarith
    · have h7 := q.third hd he hjm.symm hij (i := m) (j := i) (by rw [hi]; exact hb)
      rw [hi, hj] at h7
      have : c * (q.R i - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h6 | h6
      · exact h0 h6
      · linarith
  obtain ⟨l,hl⟩ := hβ
  rcases hall l with rfl | rfl | rfl | rfl <;> contradiction

end same

/-- The sign of a speed. -/
def τ (i : Fin 4) : ℝ := if 0 < q.β i then 1 else -1

theorem τ_sq (i : Fin 4) : q.τ i * q.τ i = 1 := by unfold τ; split <;> norm_num

theorem τ_mul {i : Fin 4} (h : q.β i ≠ 0) : 0 < q.τ i * q.β i := by
  unfold τ
  split
  · linarith
  · rcases lt_or_gt_of_ne h with h1 | h1
    · linarith
    · contradiction

/-- The direction of a pair with different positions. -/
def Dir (i j : Fin 4) : Prop := q.v j (q.e i) = q.τ i

theorem not_dir {i j : Fin 4} (he : q.e i ≠ q.e j) (h : ¬ q.Dir i j) : q.v j (q.e i) = -q.τ i := by
  unfold Dir τ at *
  by_cases hb : 0 < q.β i
  · rw [if_pos hb] at h ⊢
    exact (q.eps he).resolve_left h
  · rw [if_neg hb] at h ⊢
    rw [neg_neg]
    exact (q.eps he).resolve_right h

theorem dir_symm (hd : 8 ≤ d) (hβ : ∀ i, q.β i ≠ 0) {i j : Fin 4} (hij : i ≠ j) (he : q.e i ≠ q.e j) :
    q.Dir i j ↔ ¬ q.Dir j i := by
  have h := q.speed i j hij
  change q.β i * (_ - q.b i / q.R i) + q.β j * (_ - q.b j / q.R j) = 0 at h
  have ri := abs_lt.mp (q.ratio hd i)
  have rj := abs_lt.mp (q.ratio hd j)
  have pi := q.τ_mul (hβ i)
  have pj := q.τ_mul (hβ j)
  have si := q.τ_sq i
  have sj := q.τ_sq j
  have ti : q.τ i = 1 ∨ q.τ i = -1 := by unfold τ; split <;> simp
  have tj : q.τ j = 1 ∨ q.τ j = -1 := by unfold τ; split <;> simp
  constructor
  · intro h1 h2
    rw [h1, h2] at h
    rcases ti with h3 | h3 <;> rcases tj with h4 | h4 <;> rw [h3] at h pi <;> rw [h4] at h pj <;> nlinarith
  · intro h2
    by_contra h1
    rw [q.not_dir he h1, q.not_dir he.symm h2] at h
    rcases ti with h3 | h3 <;> rcases tj with h4 | h4 <;> rw [h3] at h pi <;> rw [h4] at h pj <;> nlinarith

/-- The two equations of a directed pair. -/
theorem directed (hd : 8 ≤ d) {i j : Fin 4} (hij : i ≠ j) (he : q.e i ≠ q.e j) (hβ : ∀ i, q.β i ≠ 0)
    (h : q.Dir i j) : ∃ h : ℕ,
      (q.R i - q.τ i * q.b i) + (q.R j + q.τ j * q.b j) = d - 2*h ∧
      q.τ i * q.β i / q.R i * (q.R i - q.τ i * q.b i) = q.τ j * q.β j / q.R j * (q.R j + q.τ j * q.b j) ∧
      (∏ k ∈ rest (q.e i) (q.e j), q.v i k) * ∏ k ∈ rest (q.e i) (q.e j), q.v j k = (-1)^h := by
  have h2 := q.not_dir he.symm ((q.dir_symm hd hβ hij he).mp h)
  obtain ⟨m,h3,h4⟩ := q.diff_eq hij he
  refine ⟨m,?_,?_,h4⟩
  · rw [h, h2] at h3; linarith
  · have h5 := q.speed i j hij
    change q.β i * (_ - q.b i / q.R i) + q.β j * (_ - q.b j / q.R j) = 0 at h5
    rw [h, h2] at h5
    have pi := (q.pos i).ne'
    have pj := (q.pos j).ne'
    have si := q.τ_sq i
    have sj := q.τ_sq j
    have e1 : q.τ i * q.β i / q.R i * (q.R i - q.τ i * q.b i) = q.β i * (q.τ i - q.b i / q.R i) := by
      field_simp
      linear_combination -(q.β i * q.b i) * si
    have e2 : q.τ j * q.β j / q.R j * (q.R j + q.τ j * q.b j) = -(q.β j * (-q.τ j - q.b j / q.R j)) := by
      field_simp
      linear_combination (q.β j * q.b j) * sj
    rw [e1, e2]; linarith

theorem word_product {i j : Fin 4} (he : q.e i ≠ q.e j) :
    ∏ k ∈ univ.erase (q.e i), q.v i k = q.v i (q.e j) * ∏ k ∈ rest (q.e i) (q.e j), q.v i k :=
  (mul_prod_erase _ _ (mem_erase.mpr ⟨he.symm,mem_univ _⟩)).symm

theorem word_product' {i j : Fin 4} (he : q.e i ≠ q.e j) :
    ∏ k ∈ univ.erase (q.e j), q.v j k = q.v j (q.e i) * ∏ k ∈ rest (q.e i) (q.e j), q.v j k := by
  rw [q.word_product he.symm]
  congr 2
  unfold rest
  exact erase_right_comm

/-- Three different positions are never ordered transitively. -/
theorem no_trans (hd : 8 ≤ d) (hβ : ∀ i, q.β i ≠ 0) {i j k : Fin 4} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (eij : q.e i ≠ q.e j) (ejk : q.e j ≠ q.e k) (eik : q.e i ≠ q.e k)
    (h1 : q.Dir i j) (h2 : q.Dir j k) (h3 : q.Dir i k) : False := by
  obtain ⟨m1,a1,a2,a3⟩ := q.directed hd hij eij hβ h1
  obtain ⟨m2,b1,b2,b3⟩ := q.directed hd hjk ejk hβ h2
  obtain ⟨m3,c1,c2,c3⟩ := q.directed hd hik eik hβ h3
  have t : ∀ x, q.τ x = 1 ∨ q.τ x = -1 := fun x => by unfold τ; split <;> simp
  have wi := q.win hd i (t i)
  have wk := q.win hd k (ε := -q.τ k) (by rcases t k with h | h <;> rw [h] <;> simp)
  have hpj : q.τ j * q.β j / q.R j ≠ 0 := (div_pos (q.τ_mul (hβ j)) (q.pos j)).ne'
  have hj : q.τ j * q.b j = 0 := by
    have : q.R j + q.τ j * q.b j = q.R j - q.τ j * q.b j := mul_left_cancel₀ hpj (by
      rw [← a2, c2, b2])
    linarith
  rw [hj] at a1 b1
  have e1 := even_small (x := (q.R i - q.τ i * q.b i) - (q.R k + q.τ k * q.b k))
    (m := (m2:ℤ) - m1) (by push_cast; linarith) (by linarith) (by linarith)
  have wj := q.win hd j (ε := 1) (Or.inl rfl)
  have hbj : q.b j = 0 := by
    have := q.τ_sq j
    have h4 : q.τ j ≠ 0 := fun h0 => by rw [h0] at this; norm_num at this
    exact (mul_eq_zero.mp hj).resolve_left h4
  rw [hbj] at wj
  have e2 := even_small (x := (q.R i - q.τ i * q.b i) - q.R j)
    (m := (m1:ℤ) - m3) (by push_cast; linarith) (by linarith) (by linarith)
  have rj : q.R j ^ 2 = d + q.b j ^ 2 := q.rad j
  rw [hbj] at rj
  -- the common number of disagreements is even
  have n12 : m1 = m2 := by
    have : (m1:ℝ) = m2 := by linarith
    exact_mod_cast this
  have n13 : m1 = m3 := by
    have : (m1:ℝ) = m3 := by linarith
    exact_mod_cast this
  subst n12 n13
  have hev : Even m1 := by
    have e3 : 2 * q.R j = d - 2*m1 := by linarith
    obtain ⟨n,hn⟩ : ∃ n : ℤ, n = (d:ℤ) - 2*m1 := ⟨_,rfl⟩
    have e4 : n^2 = 4*d := by
      have : ((n:ℤ):ℝ)^2 = 4*d := by
        rw [hn]; push_cast; rw [← e3]; linarith
      exact_mod_cast this
    have hn2 : Even n := by
      have : Even (n^2) := by rw [e4]; exact ⟨2*d,by ring⟩
      exact (Int.even_pow' two_ne_zero).mp this
    obtain ⟨a,ha⟩ := hn2
    have e5 : a^2 = d := by rw [ha] at e4; nlinarith
    have ha2 : Even a := by
      have : Even (a^2) := by rw [e5]; exact ⟨a + m1,by linarith⟩
      exact (Int.even_pow' two_ne_zero).mp this
    obtain ⟨c,hc⟩ := ha2
    have e6 : (m1:ℤ) = 2*(c^2 - c) := by rw [hc] at e5 ha; nlinarith
    have : Even (m1:ℤ) := ⟨c^2-c,by linarith⟩
    exact_mod_cast this
  rw [hev.neg_one_pow] at a3 b3 c3
  have n1 := q.not_dir eij.symm ((q.dir_symm hd hβ hij eij).mp h1)
  have n2 := q.not_dir ejk.symm ((q.dir_symm hd hβ hjk ejk).mp h2)
  have n3 := q.not_dir eik.symm ((q.dir_symm hd hβ hik eik).mp h3)
  have p1 : (∏ k ∈ univ.erase (q.e i), q.v i k) * ∏ k ∈ univ.erase (q.e j), q.v j k = -(q.τ i * q.τ j) := by
    rw [q.word_product eij, q.word_product' eij, n1, h1]
    linear_combination -(q.τ i * q.τ j) * a3
  have p2 : (∏ k ∈ univ.erase (q.e j), q.v j k) * ∏ l ∈ univ.erase (q.e k), q.v k l = -(q.τ j * q.τ k) := by
    rw [q.word_product ejk, q.word_product' ejk, n2, h2]
    linear_combination -(q.τ j * q.τ k) * b3
  have p3 : (∏ k ∈ univ.erase (q.e i), q.v i k) * ∏ l ∈ univ.erase (q.e k), q.v k l = -(q.τ i * q.τ k) := by
    rw [q.word_product eik, q.word_product' eik, n3, h3]
    linear_combination -(q.τ i * q.τ k) * c3
  set P := ∏ k ∈ univ.erase (q.e i), q.v i k
  set Q := ∏ k ∈ univ.erase (q.e j), q.v j k
  set S := ∏ l ∈ univ.erase (q.e k), q.v k l
  have h7 : (P*Q)*(Q*S)*(P*S) = -((q.τ i * q.τ i)*(q.τ j * q.τ j)*(q.τ k * q.τ k)) := by
    rw [p1, p2, p3]; ring
  rw [q.τ_sq, q.τ_sq, q.τ_sq] at h7
  nlinarith [sq_nonneg (P*Q*S)]

/-- Entries at one position with opposite speeds are close. -/
theorem close {a b R S β β' : ℝ} (hR : 2 < R) (hS : 2 < S) (hs : β * β' < 0)
    (h : β * (b - a/R) + β' * (a - b/S) = 0)
    (a1 : -1 < a) (a2 : a < 1) (b1 : -1 < b) (b2 : b < 1) : -1 < a - b ∧ a - b < 1 := by
  have h1 : 0 ≤ (b - a/R) * (a - b/S) := by
    by_contra! hx
    have h2 : β * (b - a/R) = -(β' * (a - b/S)) := by linarith
    have h3 : (β * β') * ((b - a/R) * (a - b/S)) = -(β' * (a - b/S))^2 := by
      calc _ = (β * (b - a/R)) * (β' * (a - b/S)) := by ring
        _ = _ := by rw [h2]; ring
    nlinarith [mul_pos_of_neg_of_neg hs hx, sq_nonneg (β' * (a - b/S))]
  have h2 : 0 ≤ a * b := by
    by_contra! hx
    have iR : 0 < 1/R := by positivity
    have iS : 0 < 1/S := by positivity
    have h3 : (b - a/R) * (a - b/S) = a*b*(1 + (1/R)*(1/S)) - (1/S)*b^2 - (1/R)*a^2 := by
      field_simp; ring
    rw [h3] at h1
    nlinarith [mul_pos iR iS, mul_nonneg iS.le (sq_nonneg b), mul_nonneg iR.le (sq_nonneg a),
      mul_neg_of_neg_of_pos hx (by positivity : 0 < 1 + (1/R)*(1/S))]
  constructor <;> by_contra! hx <;> nlinarith

/-- Monotonicity of the radius. -/
theorem mono {d R S B C : ℝ} (r1 : 2 < R) (r2 : 2 < S) (r3 : R^2 = d + B^2) (r4 : S^2 = d + C^2) (r5 : |B| < 1)
    (r6 : |C| < 1) (r7 : C < B) : R - B < S - C ∧ S + C < R + B := by
  obtain ⟨r5a,r5b⟩ := abs_lt.mp r5
  obtain ⟨r6a,r6b⟩ := abs_lt.mp r6
  have h1 : (R - S)*(R+S) = (B-C)*(B+C) := by linear_combination r3 - r4
  have h2 : 0 < R + S := by linarith
  constructor
  · by_contra! hx
    have h3 : (B-C)*(R+S) ≤ (R-S)*(R+S) := mul_le_mul_of_nonneg_right (by linarith) h2.le
    have h4 : 0 < (B-C)*(R+S-(B+C)) := mul_pos (by linarith) (by linarith)
    linarith
  · by_contra! hx
    have h3 : (B-C)*(R+S) ≤ (S-R)*(R+S) := mul_le_mul_of_nonneg_right (by linarith) h2.le
    have h4 : 0 < (B-C)*(R+S+(B+C)) := mul_pos (by linarith) (by linarith)
    linarith

/-- Two points at one position with opposite speeds see opposite signs. -/
theorem opp {a a' c ε ε' R S T b b' b'' σ : ℝ} (r1 : 2 < R) (r2 : 2 < S) (r3 : 2 < T) (hs : a * a' < 0)
    (h1 : |b| < 1) (h2 : |b'| < 1) (h3 : |b''| < 1) (hσ : σ = 1 ∨ σ = -1) (hε : ε = 1 ∨ ε = -1)
    (hε' : ε' = 1 ∨ ε' = -1) (f1 : a * (σ * R - b) + c * (ε * T - b'') = 0)
    (f2 : a' * (σ * S - b') + c * (ε' * T - b'') = 0) : ε' = -ε := by
  obtain ⟨u1,u2⟩ := abs_lt.mp h1
  obtain ⟨u3,u4⟩ := abs_lt.mp h2
  obtain ⟨u5,u6⟩ := abs_lt.mp h3
  by_contra hne
  have hεε : ε' = ε := by
    rcases hε with h | h <;> rcases hε' with h' | h'
    · rw [h, h']
    · exact absurd (by rw [h, h']) hne
    · exact absurd (by rw [h, h']; norm_num) hne
    · rw [h, h']
  rw [hεε] at f2
  have g1 : a * a' * ((σ*R - b)*(σ*S - b')) = (c * (ε*T - b''))^2 := by
    calc _ = (a*(σ*R - b))*(a'*(σ*S - b')) := by ring
      _ = _ := by rw [show a*(σ*R - b) = -(c * (ε*T - b'')) by linarith,
        show a'*(σ*S - b') = -(c * (ε*T - b'')) by linarith]; ring
  have g2 : 0 < (σ*R - b)*(σ*S - b') := by
    rcases hσ with h | h <;> rw [h]
    · exact mul_pos (by linarith) (by linarith)
    · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  nlinarith [mul_neg_of_neg_of_pos hs g2, sq_nonneg (c * (ε*T - b''))]

/-- The equations of two repeated positions, with all signs normalized. -/
theorem two_pairs {d : ℝ} {h13 h23 h14 h24 : ℕ} (hev : Even (h13+h23+h14+h24))
    {B1 B2 P3 P4 a1 a2 a3 a4 R1 R2 R3 R4 : ℝ} (k1 : 2 < R1) (k2 : 2 < R2) (k3 : 2 < R3) (k4 : 2 < R4)
    (q1 : R1^2 = d + B1^2) (q2 : R2^2 = d + B2^2) (q3 : R3^2 = d + P3^2) (q4 : R4^2 = d + P4^2)
    (l1 : |B1| < 1) (l2 : |B2| < 1) (l3 : |P3| < 1) (l4 : |P4| < 1)
    (c1 : -1 < B1 - B2) (c2 : B1 - B2 < 1) (c3 : -1 < P3 - P4) (c4 : P3 - P4 < 1)
    (s1 : a1 * a2 < 0) (s2 : a3 * a4 < 0)
    (f1 : a1*(R1-B1) + a3*(R3-P3) = 0) (f2 : a2*(R2-B2) - a3*(R3+P3) = 0)
    (f3 : -(a1*(R1+B1)) + a4*(R4-P4) = 0) (f4 : -(a2*(R2+B2)) - a4*(R4+P4) = 0)
    (K1 : R1-B1+(R3-P3) = d - 2*h13) (K2 : R2-B2+(R3+P3) = d - 2*h23)
    (K3 : R1+B1+(R4-P4) = d - 2*h14) (K4 : R2+B2+(R4+P4) = d - 2*h24) : B1 = 0 ∧ B2 = 0 ∧ P3 = 0 := by
  obtain ⟨l1a,l1b⟩ := abs_lt.mp l1
  obtain ⟨l2a,l2b⟩ := abs_lt.mp l2
  obtain ⟨l3a,l3b⟩ := abs_lt.mp l3
  obtain ⟨l4a,l4b⟩ := abs_lt.mp l4
  obtain ⟨m,hm⟩ := hev
  have hmR : (h13:ℝ)+h23+h14+h24 = m + m := by exact_mod_cast hm
  have z : B1 - B2 + (P3 - P4) = 0 := by
    refine even_small (m := (m:ℤ) - h14 - h23) ?_ (by linarith) (by linarith)
    push_cast; linarith
  have pr : (R1-B1)*(R2+B2)*((R3+P3)*(R4-P4)) = (R2-B2)*(R1+B1)*((R3-P3)*(R4+P4)) := by
    have g1 : a1*a2*((R1-B1)*(R2+B2)) = a3*a4*((R3-P3)*(R4+P4)) := by
      have y1 : a1*(R1-B1) = -(a3*(R3-P3)) := by linarith
      have y2 : a2*(R2+B2) = -(a4*(R4+P4)) := by linarith
      calc _ = (a1*(R1-B1))*(a2*(R2+B2)) := by ring
        _ = _ := by rw [y1, y2]; ring
    have g2 : a1*a2*((R2-B2)*(R1+B1)) = a3*a4*((R3+P3)*(R4-P4)) := by
      have y1 : a2*(R2-B2) = a3*(R3+P3) := by linarith
      have y2 : a1*(R1+B1) = a4*(R4-P4) := by linarith
      calc _ = (a2*(R2-B2))*(a1*(R1+B1)) := by ring
        _ = _ := by rw [y1, y2]; ring
    have hne : (a1*a2)*(a3*a4) ≠ 0 := mul_ne_zero s1.ne s2.ne
    refine mul_left_cancel₀ hne ?_
    calc _ = (a1*a2*((R1-B1)*(R2+B2))) * (a3*a4*((R3+P3)*(R4-P4))) := by ring
      _ = _ := by rw [g1, ← g2]; ring
  have hBB : B1 = B2 := by
    rcases lt_trichotomy B1 B2 with hlt | heq | hgt
    · obtain ⟨u1,u2⟩ := mono k2 k1 q2 q1 l2 l1 hlt
      obtain ⟨u3,u4⟩ := mono k3 k4 q3 q4 l3 l4 (by linarith)
      have v1 : (R2-B2)*(R1+B1) < (R1-B1)*(R2+B2) :=
        mul_lt_mul'' u1 u2 (by linarith) (by linarith)
      have v2 : (R3-P3)*(R4+P4) < (R3+P3)*(R4-P4) := by
        have := mul_lt_mul'' u3 u4 (by linarith) (by linarith)
        linarith
      have := mul_lt_mul'' v1 v2 (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))
      linarith
    · exact heq
    · obtain ⟨u1,u2⟩ := mono k1 k2 q1 q2 l1 l2 hgt
      obtain ⟨u3,u4⟩ := mono k4 k3 q4 q3 l4 l3 (by linarith)
      have v1 : (R1-B1)*(R2+B2) < (R2-B2)*(R1+B1) :=
        mul_lt_mul'' u1 u2 (by linarith) (by linarith)
      have v2 : (R3+P3)*(R4-P4) < (R3-P3)*(R4+P4) := by
        have := mul_lt_mul'' u3 u4 (by linarith) (by linarith)
        linarith
      have := mul_lt_mul'' v1 v2 (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))
      linarith
  have hPP : P3 = P4 := by linarith
  subst hBB hPP
  have hR : R1 = R2 := (pow_left_inj₀ (by linarith) (by linarith) two_ne_zero).mp (q1.trans q2.symm)
  have hR' : R3 = R4 := (pow_left_inj₀ (by linarith) (by linarith) two_ne_zero).mp (q3.trans q4.symm)
  subst hR hR'
  have z1 := even_small (x := 2*B1) (m := (h13:ℤ) - h14) (by push_cast; linarith) (by linarith) (by linarith)
  have z2 := even_small (x := 2*P3) (m := (h13:ℤ) - h23) (by push_cast; linarith) (by linarith) (by linarith)
  exact ⟨by linarith,by linarith,by linarith⟩

set_option maxHeartbeats 800000 in
/-- Two positions with two points each, of opposite speeds. -/
theorem no_two_pairs (hd : 8 ≤ d) {i j k l : Fin 4} (hij : i ≠ j) (hkl : k ≠ l) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (e1 : q.e i = q.e j) (e2 : q.e k = q.e l) (e3 : q.e i ≠ q.e k)
    (s1 : q.β i * q.β j < 0) (s2 : q.β k * q.β l < 0) : False := by
  obtain ⟨h13,a13,b13⟩ := q.diff_eq hik e3
  obtain ⟨h23,a23,b23⟩ := q.diff_eq hjk (e1 ▸ e3)
  obtain ⟨h14,a14,b14⟩ := q.diff_eq hil (e2 ▸ e3)
  obtain ⟨h24,a24,b24⟩ := q.diff_eq hjl (e1 ▸ e2 ▸ e3)
  rw [← e1] at a23 b23 a24 b24
  rw [← e2] at a14 b14 a24 b24
  have hev : Even (h13+h23+h14+h24) := by
    have t : ∀ x, (∀ k' ∈ rest (q.e i) (q.e k), q.v x k' = 1 ∨ q.v x k' = -1) →
        (∏ k' ∈ rest (q.e i) (q.e k), q.v x k') ^ 2 = 1 := fun x hx => by
      rcases sign_prod _ _ hx with h | h <;> rw [h] <;> norm_num
    have m1 : ∀ k' ∈ rest (q.e i) (q.e k), k' ≠ q.e i := fun k' hk' => ne_of_mem_erase (mem_of_mem_erase hk')
    have m2 : ∀ k' ∈ rest (q.e i) (q.e k), k' ≠ q.e k := fun k' hk' => ne_of_mem_erase hk'
    have t1 := t i fun k' hk' => q.sign i k' (m1 k' hk')
    have t2 := t j fun k' hk' => q.sign j k' (e1 ▸ m1 k' hk')
    have t3 := t k fun k' hk' => q.sign k k' (m2 k' hk')
    have t4 := t l fun k' hk' => q.sign l k' (e2 ▸ m2 k' hk')
    have : ((-1:ℝ))^(h13+h23+h14+h24) = 1 := by
      rw [pow_add, pow_add, pow_add, ← b13, ← b23, ← b14, ← b24]
      calc _ = (∏ k' ∈ rest (q.e i) (q.e k), q.v i k') ^ 2 * (∏ k' ∈ rest (q.e i) (q.e k), q.v j k') ^ 2 *
          (∏ k' ∈ rest (q.e i) (q.e k), q.v k k') ^ 2 * (∏ k' ∈ rest (q.e i) (q.e k), q.v l k') ^ 2 := by ring
        _ = 1 := by rw [t1, t2, t3, t4]; norm_num
    by_contra ho
    rw [Nat.not_even_iff_odd] at ho
    rw [ho.neg_one_pow] at this
    norm_num at this
  have p13 := q.speed i k hik
  have p23 := q.speed j k hjk
  have p14 := q.speed i l hil
  have p24 := q.speed j l hjl
  have p12 := q.speed i j hij
  have p34 := q.speed k l hkl
  rw [← e1] at p23 p24
  rw [← e2] at p14 p24
  have x1 : q.v j (q.e i) = q.b j := by rw [e1]; rfl
  have x2 : q.v i (q.e j) = q.b i := by rw [← e1]; rfl
  have x3 : q.v l (q.e k) = q.b l := by rw [e2]; rfl
  have x4 : q.v k (q.e l) = q.b k := by rw [← e2]; rfl
  have y : ∀ x, q.v x (q.e x) = q.b x := fun _ => rfl
  simp only [x1, x2, x3, x4, y] at p13 p23 p14 p24 p12 p34
  obtain ⟨g,g1⟩ := q.same_eq hij e1
  have σ1 := q.eps e3
  have σ2 := q.eps (e2 ▸ e3 : q.e i ≠ q.e l)
  have π1 := q.eps e3.symm
  have π2 := q.eps (e1 ▸ e3.symm : q.e k ≠ q.e j)
  have ri := abs_lt.mp (q.ratio hd i)
  have rj := abs_lt.mp (q.ratio hd j)
  have rk := abs_lt.mp (q.ratio hd k)
  have rl := abs_lt.mp (q.ratio hd l)
  have Bi := q.big hd i
  have Bj := q.big hd j
  have Bk := q.big hd k
  have Bl := q.big hd l
  have li : -1 < q.b i := q.lo i
  have ui : q.b i < 1 := q.hi i
  have lj : -1 < q.b j := q.lo j
  have uj : q.b j < 1 := q.hi j
  have lk : -1 < q.b k := q.lo k
  have uk : q.b k < 1 := q.hi k
  have ll : -1 < q.b l := q.lo l
  have ul : q.b l < 1 := q.hi l
  have Ri : q.R i ^ 2 = d + q.b i ^ 2 := q.rad i
  have Rj : q.R j ^ 2 = d + q.b j ^ 2 := q.rad j
  have Rk : q.R k ^ 2 = d + q.b k ^ 2 := q.rad k
  have Rl : q.R l ^ 2 = d + q.b l ^ 2 := q.rad l
  have cij := close Bi Bj s1 p12 li ui lj uj
  have ckl := close Bk Bl s2 p34 lk uk ll ul
  have hd0 : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hzero : q.b i = 0 ∧ q.b j = 0 ∧ q.b k = 0 := by
    have ni := (by linarith : q.R i ≠ 0)
    have nj := (by linarith : q.R j ≠ 0)
    have nk := (by linarith : q.R k ≠ 0)
    have nl := (by linarith : q.R l ≠ 0)
    have d1 : ∀ x (ε : ℝ), q.R x ≠ 0 → q.β x * (ε - q.b x / q.R x) = q.β x / q.R x * (ε * q.R x - q.b x) :=
      fun x ε hx => by field_simp
    rw [d1 i _ ni, d1 k _ nk] at p13
    rw [d1 j _ nj, d1 k _ nk] at p23
    rw [d1 i _ ni, d1 l _ nl] at p14
    rw [d1 j _ nj, d1 l _ nl] at p24
    have sa : q.β i / q.R i * (q.β j / q.R j) < 0 := by
      rw [div_mul_div_comm]; exact div_neg_of_neg_of_pos s1 (mul_pos (by linarith) (by linarith))
    have sb : q.β k / q.R k * (q.β l / q.R l) < 0 := by
      rw [div_mul_div_comm]; exact div_neg_of_neg_of_pos s2 (mul_pos (by linarith) (by linarith))
    set a1 := q.β i / q.R i
    set a2 := q.β j / q.R j
    set a3 := q.β k / q.R k
    set a4 := q.β l / q.R l
    have ai : |q.b i| < 1 := abs_lt.mpr ⟨li,ui⟩
    have aj : |q.b j| < 1 := abs_lt.mpr ⟨lj,uj⟩
    have ak : |q.b k| < 1 := abs_lt.mpr ⟨lk,uk⟩
    have al : |q.b l| < 1 := abs_lt.mpr ⟨ll,ul⟩
    have o1 := opp Bi Bj Bk sa ai aj ak σ1 π1 π2 p13 p23
    have o2 := opp Bk Bl Bi sb ak al ai π1 σ1 σ2 (by rw [add_comm]; exact p13) (by rw [add_comm]; exact p14)
    rw [o1] at p23 p24 a23 a24
    rw [o2] at p14 p24 a14 a24
    set σ := q.v k (q.e i)
    set π := q.v i (q.e k)
    have hσ2 : σ*σ = 1 := by rcases σ1 with h | h <;> rw [h] <;> norm_num
    have hπ2 : π*π = 1 := by rcases π1 with h | h <;> rw [h] <;> norm_num
    have aσ : |σ| = 1 := by rcases σ1 with h | h <;> rw [h] <;> norm_num
    have aπ : |π| = 1 := by rcases π1 with h | h <;> rw [h] <;> norm_num
    have c1 : -1 < σ*(q.b i) - σ*(q.b j) ∧ σ*(q.b i) - σ*(q.b j) < 1 := by
      rcases σ1 with h | h <;> rw [h] <;> constructor <;> linarith
    have c2 : -1 < π*(q.b k) - π*(q.b l) ∧ π*(q.b k) - π*(q.b l) < 1 := by
      rcases π1 with h | h <;> rw [h] <;> constructor <;> linarith
    obtain ⟨z1,z2,z3⟩ := two_pairs (d := d) (B1 := σ*q.b i) (B2 := σ*q.b j) (P3 := π*q.b k) (P4 := π*q.b l) (a1 := a1*σ)
      (a2 := a2*σ) (a3 := a3*π) (a4 := a4*π) hev Bi Bj Bk Bl
      (by linear_combination Ri - (q.b i)^2*hσ2) (by linear_combination Rj - (q.b j)^2*hσ2)
      (by linear_combination Rk - (q.b k)^2*hπ2) (by linear_combination Rl - (q.b l)^2*hπ2)
      (by rw [abs_mul, aσ, one_mul]; exact ai) (by rw [abs_mul, aσ, one_mul]; exact aj)
      (by rw [abs_mul, aπ, one_mul]; exact ak) (by rw [abs_mul, aπ, one_mul]; exact al)
      c1.1 c1.2 c2.1 c2.2
      (by have : a1*σ*(a2*σ) = a1*a2 := by linear_combination a1*a2*hσ2
          rw [this]; exact sa)
      (by have : a3*π*(a4*π) = a3*a4 := by linear_combination a3*a4*hπ2
          rw [this]; exact sb)
      (by linear_combination p13 - a1*q.b i*hσ2 - a3*q.b k*hπ2)
      (by linear_combination p23 - a2*q.b j*hσ2 - a3*q.b k*hπ2)
      (by linear_combination p14 - a1*q.b i*hσ2 - a4*q.b l*hπ2)
      (by linear_combination p24 - a2*q.b j*hσ2 - a4*q.b l*hπ2)
      (by linarith) (by linarith) (by linarith) (by linarith)
    have nσ : σ ≠ 0 := fun h => by rw [h] at hσ2; norm_num at hσ2
    have nπ : π ≠ 0 := fun h => by rw [h] at hπ2; norm_num at hπ2
    exact ⟨(mul_eq_zero.mp z1).resolve_left nσ,(mul_eq_zero.mp z2).resolve_left nσ,
      (mul_eq_zero.mp z3).resolve_left nπ⟩
  obtain ⟨z1,z2,z3⟩ := hzero
  rw [z1] at Ri a13 g1
  rw [z2] at Rj g1
  rw [z3] at Rk a13
  have r1 : q.R i = q.R j := (pow_left_inj₀ (by linarith) (by linarith) two_ne_zero).mp (Ri.trans Rj.symm)
  have r2 : q.R i = q.R k := (pow_left_inj₀ (by linarith) (by linarith) two_ne_zero).mp (Ri.trans Rk.symm)
  have : (2:ℝ)*g = 2*h13 + 1 := by linarith
  have : 2*g = 2*h13 + 1 := by exact_mod_cast this
  omega

set_option maxHeartbeats 800000 in
/-- A nonzero first-order motion forces two zero entries at one position. -/
theorem first_order (hd : 8 ≤ d) (hβ : ∃ i, q.β i ≠ 0) :
    (∀ i j, q.e i = q.e j ∧ q.b i = 0) ∨
    ∃ i j, i ≠ j ∧ q.e i = q.e j ∧ q.b i = 0 ∧ q.b j = 0 ∧ q.β i = q.β j ∧ q.β i ≠ 0 := by
  by_cases he : ∀ i j, q.e i = q.e j
  · exact Or.inl fun i j => ⟨he i j,q.all_same hd he hβ i⟩
  right
  -- a zero speed propagates between different positions
  have prop : ∀ i j, q.e i ≠ q.e j → q.β i = 0 → q.β j = 0 := by
    intro i j hij h0
    have h := q.speed i j fun h => hij (by rw [h])
    rw [h0, zero_mul, zero_add] at h
    refine (mul_eq_zero.mp h).resolve_right fun hx => ?_
    have rj := abs_lt.mp (q.ratio hd j)
    change _ - q.b j / q.R j = 0 at hx
    rcases q.eps hij.symm with h1 | h1 <;> rw [h1] at hx <;> linarith
  have hall : ∀ i, q.β i ≠ 0 := by
    intro i hi
    obtain ⟨j,hj⟩ := hβ
    push Not at he
    obtain ⟨a,b,hab⟩ := he
    by_cases h1 : q.e i = q.e j
    · by_cases h2 : q.e a = q.e i
      · have h3 : q.e i ≠ q.e b := h2 ▸ hab
        exact hj (prop b j (h1 ▸ h3.symm) (prop i b h3 hi))
      · exact hj (prop a j (h1 ▸ h2) (prop i a (Ne.symm h2) hi))
    · exact hj (prop i j h1 hi)
  by_contra hno
  push Not at hno
  -- points at one position have opposite speeds, and at most two share a position
  have hopp : ∀ i j, i ≠ j → q.e i = q.e j → q.β i * q.β j < 0 := by
    intro i j hij heq
    by_contra! hx
    have hpos : 0 < q.β i * q.β j := lt_of_le_of_ne hx (mul_ne_zero (hall i) (hall j)).symm
    have : ∃ k, q.e i ≠ q.e k := by
      by_contra! h
      exact he fun a b => (h a).symm.trans (h b)
    obtain ⟨k,hk⟩ := this
    obtain ⟨h1,h2,h3⟩ := q.same_sign hd hij heq hk hpos
    exact hno i j hij heq h1 h2 h3 |> hall i
  have hthree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → q.e i = q.e j → q.e j ≠ q.e k := by
    intro i j k hij hjk hik h1 h2
    have a1 := hopp i j hij h1
    have a2 := hopp j k hjk h2
    have a3 := hopp i k hik (h1.trans h2)
    nlinarith [mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg a1 a2) a3) (by norm_num : (-1:ℝ) < 0),
      sq_nonneg (q.β i * q.β j * q.β k)]
  have nt := @no_trans d q hd hall
  have ds := @dir_symm d q hd hall
  by_cases hpair : ∃ i j, i ≠ j ∧ q.e i = q.e j
  · obtain ⟨i,j,hij,heq⟩ := hpair
    obtain ⟨k,l,hk1,hk2,hl1,hl2,hkl,_⟩ := complement i j hij
    have ejk := hthree i j k hij hk2.symm hk1.symm heq
    have ejl := hthree i j l hij hl2.symm hl1.symm heq
    have eik : q.e i ≠ q.e k := heq ▸ ejk
    have eil : q.e i ≠ q.e l := heq ▸ ejl
    by_cases ekl : q.e k = q.e l
    · exact q.no_two_pairs hd hij hkl hk1.symm hl1.symm hk2.symm hl2.symm heq ekl eik
        (hopp i j hij heq) (hopp k l hkl ekl)
    · -- the directions at the two points are opposite
      have hτ : q.τ j = -q.τ i := by
        have := hopp i j hij heq
        have p1 := q.τ_mul (hall i)
        have p2 := q.τ_mul (hall j)
        have ti : q.τ i = 1 ∨ q.τ i = -1 := by unfold τ; split <;> simp
        have tj : q.τ j = 1 ∨ q.τ j = -1 := by unfold τ; split <;> simp
        rcases ti with h1 | h1 <;> rcases tj with h2 | h2 <;> rw [h1] at p1 ⊢ <;> rw [h2] at p2 ⊢ <;>
          first | (norm_num; done) | (exfalso; nlinarith)
      have hflip : ∀ m, q.e i ≠ q.e m → (q.Dir j m ↔ ¬ q.Dir i m) := by
        intro m hm
        have ts := q.τ_sq i
        unfold Dir
        rw [← heq, hτ]
        constructor
        · intro h1 h2
          rw [h2] at h1
          nlinarith
        · intro h; exact q.not_dir hm h
      have f1 := hflip k eik
      have f2 := hflip l eil
      have d1 := ds hk1.symm eik
      have d2 := ds hl1.symm eil
      have d3 := ds hk2.symm ejk
      have d4 := ds hl2.symm ejl
      have d5 := ds hkl ekl
      have g1 : ¬ q.Dir i k → q.Dir k i := fun h => not_not.mp (mt d1.mpr h)
      have g2 : ¬ q.Dir i l → q.Dir l i := fun h => not_not.mp (mt d2.mpr h)
      have g3 : q.Dir i k → q.Dir k j := fun h => not_not.mp (mt d3.mpr (mt f1.mp (not_not.mpr h)))
      have g4 : q.Dir i l → q.Dir l j := fun h => not_not.mp (mt d4.mpr (mt f2.mp (not_not.mpr h)))
      have g5 : ¬ q.Dir k l → q.Dir l k := fun h => not_not.mp (mt d5.mpr h)
      have elk := Ne.symm ekl
      by_cases c1 : q.Dir i k <;> by_cases c2 : q.Dir i l <;> by_cases c3 : q.Dir k l
      · exact nt hk1.symm hkl hl1.symm eik ekl eil c1 c3 c2
      · exact nt hl1.symm hkl.symm hk1.symm eil elk eik c2 (g5 c3) c1
      · exact nt hk2 hl2.symm hkl ejk.symm ejl ekl (g3 c1) (f2.mpr c2) c3
      · exact nt hl1 hk1.symm hkl.symm eil.symm eik elk (g2 c2) c1 (g5 c3)
      · exact nt hk1 hl1.symm hkl eik.symm eil ekl (g1 c1) c2 c3
      · exact nt hl2 hk2.symm hkl.symm ejl.symm ejk elk (g4 c2) (f1.mpr c1) (g5 c3)
      · exact nt hkl hl1 hk1 ekl eil.symm eik.symm c3 (g2 c2) (g1 c1)
      · exact nt hkl.symm hk1 hl1 elk eik.symm eil.symm (g5 c3) (g1 c1) (g2 c2)
  · push Not at hpair
    have two : ∀ x y : Fin 4, x ≠ 0 → y ≠ 0 → x ≠ y → (q.Dir 0 x ↔ q.Dir 0 y) → False := by
      intro x y hx hy hxy h
      have e1 := hpair 0 x hx.symm
      have e2 := hpair 0 y hy.symm
      have e3 := hpair x y hxy
      by_cases c1 : q.Dir 0 x
      · have c2 := h.mp c1
        by_cases c3 : q.Dir x y
        · exact nt hx.symm hxy hy.symm e1 e3 e2 c1 c3 c2
        · exact nt hy.symm hxy.symm hx.symm e2 e3.symm e1 c2 (not_not.mp (mt (ds hxy e3).mpr c3)) c1
      · have c2 := not_not.mp (mt (ds hy.symm e2).mpr (mt h.mpr c1))
        have c1' := not_not.mp (mt (ds hx.symm e1).mpr c1)
        by_cases c3 : q.Dir x y
        · exact nt hxy hy hx e3 e2.symm e1.symm c3 c2 c1'
        · exact nt hxy.symm hx hy e3.symm e1.symm e2.symm (not_not.mp (mt (ds hxy e3).mpr c3)) c1' c2
    by_cases c1 : q.Dir 0 1 <;> by_cases c2 : q.Dir 0 2 <;> by_cases c3 : q.Dir 0 3
    · exact two 1 2 (by decide) (by decide) (by decide) (iff_of_true c1 c2)
    · exact two 1 2 (by decide) (by decide) (by decide) (iff_of_true c1 c2)
    · exact two 1 3 (by decide) (by decide) (by decide) (iff_of_true c1 c3)
    · exact two 2 3 (by decide) (by decide) (by decide) (iff_of_false c2 c3)
    · exact two 2 3 (by decide) (by decide) (by decide) (iff_of_true c2 c3)
    · exact two 1 3 (by decide) (by decide) (by decide) (iff_of_false c1 c3)
    · exact two 1 2 (by decide) (by decide) (by decide) (iff_of_false c1 c2)
    · exact two 1 2 (by decide) (by decide) (by decide) (iff_of_false c1 c2)

end Quad

#print axioms Quad.first_order

end ContactProofs.PaperA.Speeds
