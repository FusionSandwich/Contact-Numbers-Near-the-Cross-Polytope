/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import Mathlib

/-! # A point with two free entries, a cap and a point with one free entry

The arithmetic of Theorem `th:dichotomy` when a cap occurs. Here `r = √(d+1)`. -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA.Pair

/-- An integral identity in `r` with `r² = n` not a square also holds for `-r`. -/
theorem conj {n : ℤ} {r : ℝ} (hr : r * r = n) (hn : ∀ m : ℤ, n ≠ m * m) (f : MvPolynomial (Fin 3) ℤ)
    (D P B : ℤ × ℤ) (h : MvPolynomial.aeval (![D.1 + D.2 * r,P.1 + P.2 * r,B.1 + B.2 * r] : Fin 3 → ℝ) f = 0) :
    MvPolynomial.aeval (![D.1 - D.2 * r,P.1 - P.2 * r,B.1 - B.2 * r] : Fin 3 → ℝ) f = 0 := by
  let g : Fin 3 → ℤ√n := ![⟨D.1,D.2⟩,⟨P.1,P.2⟩,⟨B.1,B.2⟩]
  have hr' : -r * -r = n := by rw [neg_mul_neg, hr]
  have e : ∀ (t : ℝ) (ht : t * t = n), MvPolynomial.aeval (fun i => Zsqrtd.lift ⟨t,ht⟩ (g i)) f =
      Zsqrtd.lift ⟨t,ht⟩ (MvPolynomial.aeval g f) := by
    intro t ht
    have := MvPolynomial.map_aeval g (Zsqrtd.lift ⟨t,ht⟩) f
    rw [this, MvPolynomial.aeval_def]
    congr 1
    exact RingHom.ext_int _ _
  have e1 : (fun i => Zsqrtd.lift ⟨r,hr⟩ (g i)) = ![D.1 + D.2 * r,P.1 + P.2 * r,B.1 + B.2 * r] := by
    ext i; fin_cases i <;> simp [g]
  have e2 : (fun i => Zsqrtd.lift ⟨-r,hr'⟩ (g i)) = ![D.1 - D.2 * r,P.1 - P.2 * r,B.1 - B.2 * r] := by
    ext i; fin_cases i <;> simp [g] <;> ring
  rw [← e1, e] at h
  have h0 : MvPolynomial.aeval g f = 0 := Zsqrtd.lift_injective ⟨r,hr⟩ hn (by rw [h, map_zero])
  rw [← e2, e, h0, map_zero]

/-- The common data: `d+1` is not an odd square, and `r = √(d+1)`. -/
structure Base (d : ℕ) (r : ℝ) : Prop where
  big : 8 ≤ d
  pos : 0 < r
  sq : r^2 = d+1
  odd : ∀ n : ℤ, (n:ℝ) = r → Even n

variable {d : ℕ} {r : ℝ}

theorem Base.three (h : Base d r) : 3 < r := by
  have h1 : (8:ℝ) ≤ d := by exact_mod_cast h.big
  have h2 : 3 ≤ r := by nlinarith [h.sq, h.pos]
  refine lt_of_le_of_ne h2 fun h3 => ?_
  have := h.odd 3 (by rw [← h3]; norm_num)
  exact absurd this (by decide)

theorem Base.integral (h : Base d r) {n : ℤ} (hn : (n:ℝ) = r) : 4 ≤ r ∧ Odd (d:ℤ) := by
  have h3 := h.three
  have h1 : (3:ℤ) < n := by exact_mod_cast hn ▸ h3
  have he := h.odd n hn
  refine ⟨by rw [← hn]; exact_mod_cast (by omega : 4 ≤ n),?_⟩
  have h2 : n^2 = (d:ℤ)+1 := by exact_mod_cast (hn ▸ h.sq : (n:ℝ)^2 = d+1)
  have : Even ((d:ℤ)+1) := h2 ▸ he.pow_of_ne_zero two_ne_zero
  exact Int.odd_iff.mpr (by have := Int.even_iff.mp this; omega)

theorem Base.nonsquare (h : Base d r) (hn : ¬ ∃ n : ℤ, (n:ℝ) = r) : ∀ m : ℤ, ((d:ℤ)+1) ≠ m*m := by
  intro m hm
  have h1 : (m:ℝ)*m = r*r := by rw [← _root_.sq r, h.sq]; exact_mod_cast hm.symm
  rcases mul_self_eq_mul_self_iff.mp h1 with h2 | h2
  · exact hn ⟨m,h2⟩
  · exact hn ⟨-m,by push_cast; linarith⟩

theorem Base.rational (h : Base d r) (hn : ¬ ∃ n : ℤ, (n:ℝ) = r) {a b : ℤ} (hab : (a:ℝ) = b * r) :
    b = 0 := by
  by_contra hb
  have h1 : (a:ℝ)^2 = b^2 * (d+1) := by rw [hab, mul_pow, h.sq]
  have h2 : a^2 = b^2 * (d+1) := by exact_mod_cast h1
  have h3 : b ∣ a := (Int.pow_dvd_pow_iff two_ne_zero).mp ⟨_,h2⟩
  obtain ⟨c,rfl⟩ := h3
  refine hn ⟨c,?_⟩
  have : (b:ℝ) ≠ 0 := by exact_mod_cast hb
  push_cast at hab
  exact mul_left_cancel₀ this hab

theorem Base.nine (h : Base d r) (hn : ¬ ∃ n : ℤ, (n:ℝ) = r) : 9 ≤ d := by
  have h8 : d ≠ 8 := by
    rintro rfl
    refine hn ⟨3,?_⟩
    refine (pow_left_inj₀ (by norm_num) h.pos.le two_ne_zero).mp ?_
    rw [h.sq]; norm_num
  have := h.big
  omega

/-- An integer in the unit interval about `r` is `r` when `r` is integral. -/
theorem near_integral {n D : ℤ} (hn : (n:ℝ) = r) (h1 : r - 1 < D - r) (h2 : D - r < r + 1) : (D:ℝ) = 2*r := by
  rw [← hn] at h1 h2 ⊢
  have h3 : 2*n-1 < D := by exact_mod_cast (by linarith : (2*n-1:ℝ) < D)
  have h4 : D < 2*n+1 := by exact_mod_cast (by linarith : (D:ℝ) < 2*n+1)
  have : D = 2*n := by omega
  rw [this]; push_cast; ring

/-- Opposite signs at both free entries, and the same sign of the third point. -/
theorem opposite_same (h : Base d r) {b R : ℝ} {D₁ E : ℤ} (hb : |b| < 1) (hE : Even E) (hD : Even (D₁ - d))
    (hR : R^2 = d - 1 + 2*b^2) (h1 : R - 2*b = D₁ - r) (h2 : R + 2*b = E + r) : False := by
  obtain ⟨b1,b2⟩ := abs_lt.mp hb
  have h3 := h.three
  have e1 : 2*R = D₁ + E := by linarith
  have e2 : 4*b = (E - D₁) + 2*r := by linarith
  have e3 : 2*((D₁:ℝ)+E)^2 = 8*(d-1) + ((E - D₁) + 2*r)^2 := by rw [← e1, ← e2]; linarith
  by_cases hn : ∃ n : ℤ, (n:ℝ) = r
  · obtain ⟨n,hn⟩ := hn
    obtain ⟨_,hodd⟩ := h.integral hn
    rw [← hn] at e3
    have e4 : 2*(D₁+E)^2 = 8*((d:ℤ)-1) + ((E-D₁)+2*n)^2 := by exact_mod_cast e3
    have ho : Odd ((E-D₁)+2*n) := by
      have : Odd (E - D₁) := by
        rw [Int.odd_iff] at hodd ⊢
        rw [Int.even_iff] at hE hD
        omega
      exact this.add_even (even_two_mul n)
    have : Odd (8*((d:ℤ)-1) + ((E-D₁)+2*n)^2) := Even.add_odd ⟨4*(d-1),by ring⟩ (ho.pow)
    rw [← e4] at this
    exact (Int.not_even_iff_odd.mpr this) ⟨(D₁+E)^2,by ring⟩
  · have e5 : ((2*(D₁+E)^2 - 8*(d-1) - (E-D₁)^2 - 4*(d+1) : ℤ):ℝ) = (4*(E-D₁) : ℤ) * r := by
      push_cast
      linear_combination e3 + 4 * h.sq
    have := h.rational hn e5
    have : (E:ℝ) = D₁ := by exact_mod_cast (by omega : E = D₁)
    rw [this] at e2
    linarith

/-- Opposite signs at both free entries, and the other sign of the third point. -/
theorem opposite_other (h : Base d r) {b R v q : ℝ} {D₁ D B : ℤ} (hb : |b| < 1) (hv : |v| < 1)
    (hR0 : 0 < R) (hR : R^2 = d - 1 + 2*b^2) (hq0 : 0 < q) (hq : q^2 = d + v^2) (h1 : R - 2*b = D₁ - r) (hL : q - v = D - r)
    (h2 : R + 2*b = B - (q + v)) (hD1 : r - 1 < D - r) (hD2 : D - r < r + 1) (hZ : r - 1 < q + v) : False := by
  obtain ⟨b1,b2⟩ := abs_lt.mp hb
  have h3 := h.three
  have hs := h.sq
  have hR1 : r - 1 < R := by nlinarith [sq_nonneg b]
  have hLZ : (D - r) * (q + v) = d := by rw [← hL]; linear_combination hq
  by_cases hn : ∃ n : ℤ, (n:ℝ) = r
  · obtain ⟨n,hn⟩ := hn
    obtain ⟨h4,_⟩ := h.integral hn
    rw [near_integral hn hD1 hD2] at hLZ
    have e1 : r * (2*(r - R) - (2*r - D₁ - B + r) ) = r * (q+v) := by
      have : 2*R = D₁ - r + (B - (q+v)) := by linarith
      linear_combination -r * this
    have e2 : r * (2*(r-R)) = r * ((2*n - D₁ - B + n + n : ℤ):ℝ) - 1 := by
      push_cast
      rw [hn]
      linear_combination e1 + hLZ - hs
    have hpos : 0 < r - R := by nlinarith [sq_nonneg b]
    set k : ℤ := 2*n - D₁ - B + n + n
    have hr0 : 0 < r := by linarith
    have p1 : 0 < r * (2*(r-R)) := mul_pos hr0 (by linarith)
    have hk : 0 < (k:ℝ) := by
      by_contra! hk
      have := mul_nonpos_of_nonneg_of_nonpos hr0.le hk
      linarith
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (by exact_mod_cast hk : 0 < k)
    have e3 : r - 1 ≤ r * (2*(r-R)) := by
      have := mul_le_mul_of_nonneg_left hk1 hr0.le
      linarith
    have e4 : (r-R)*(r+R) ≤ 2 := by nlinarith only [sq_nonneg b, hR, hs]
    have e5 : (r-R)*(2*r-1) ≤ (r-R)*(r+R) := mul_le_mul_of_nonneg_left (by linarith) hpos.le
    have e6 : 3/8 ≤ r - R := by
      by_contra! hx
      have := mul_lt_mul_of_pos_left hx hr0
      linarith
    have e7 : 3/8 * (2*r-1) ≤ (r-R)*(2*r-1) := mul_le_mul_of_nonneg_right e6 (by linarith)
    linarith
  · have hL0 : (0:ℝ) < D - r := by linarith
    have hP : 0 < D₁ - r := by rw [← h1]; linarith
    have key : ((D - r)*(D₁ - r))^2 + 6*((D-r)*(D₁-r))*(B*(D-r)-d) + (B*(D-r)-d)^2 = 8*(d-1)*(D-r)^2 := by
      have e1 : B*(D-r) - d = (D-r)*(R+2*b) := by rw [h2]; linear_combination hLZ
      rw [e1, ← h1]
      linear_combination 8*(D-r)^2 * hR
    have := conj (n := (d:ℤ)+1) (r := r) (by push_cast; rw [← hs]; ring) (h.nonsquare hn)
      (((MvPolynomial.X 0 * MvPolynomial.X 1)^2 + 6*(MvPolynomial.X 0 * MvPolynomial.X 1) *
        (MvPolynomial.X 2 * MvPolynomial.X 0 - MvPolynomial.C (d:ℤ)) +
        (MvPolynomial.X 2 * MvPolynomial.X 0 - MvPolynomial.C (d:ℤ))^2 - 8*(MvPolynomial.C (d:ℤ)-1)*(MvPolynomial.X 0)^2))
      (D,-1) (D₁,-1) (B,0) (by simp; linear_combination key)
    simp at this
    have hd : (d:ℝ) = r^2 - 1 := by linarith
    have hr2 : 10 ≤ r^2 := by
      have : (9:ℝ) ≤ d := by exact_mod_cast h.nine hn
      linarith
    have hB : 2*r - 4 < B := by linarith
    set L' := (D:ℝ) + r
    have hL' : 3*r - 1 < L' := by simp only [L']; linarith
    set P' := (D₁:ℝ) + r
    have hP' : 2*r < P' := by simp only [P']; linarith
    have hQ : L' * (3*r/2 - 4) < B * L' - d := by
      have a1 : (3*r-1)*r < L'*r := mul_lt_mul_of_pos_right hL' h.pos
      have a2 : L'*(2*r-4) < L'*B := mul_lt_mul_of_pos_left hB (by linarith)
      rw [hd]; nlinarith only [a1, a2, h3]
    have hLp : 0 < L' := by linarith
    have a1 : L' * (2*r) < L' * P' := mul_lt_mul_of_pos_left hP' hLp
    have hr3 : 0 < 3*r/2 - 4 := by linarith
    have a2 : (L'*(2*r))*(L'*(3*r/2-4)) < (L'*P')*(B*L'-d) :=
      mul_lt_mul'' a1 hQ (by positivity) (mul_pos hLp hr3).le
    have a3 : (L'*(2*r))^2 < (L'*P')^2 := pow_lt_pow_left₀ a1 (by positivity) two_ne_zero
    have a4 : 0 < L'^2 * (14*r^2 - 48*r + 16) := by
      refine mul_pos (by positivity) ?_
      nlinarith [sq_nonneg (r - 3.16)]
    have a5 : (L'*P')^2 + 6*((L'*P')*(B*L'-d)) + (B*L'-d)^2 = 8*(d-1)*L'^2 := by linear_combination this
    have a6 := sq_nonneg (B*L'-d)
    rw [hd] at a5 a6 a2
    linarith

/-- The free entry of the third point is one of the two free entries. -/
theorem shared (h : Base d r) {b c R v q : ℝ} {D₁ D B : ℤ} (hb : |b| < 1) (hc : |c| < 1) (hv : |v| < 1)
    (hR0 : 0 < R) (hR : R^2 = d - 1 + b^2 + c^2) (hq0 : 0 < q) (hq : q^2 = d + v^2) (h1 : R - b - c = D₁ - r)
    (hL : q - v = D - r) (hpar : Even (D - (d+1)))
    (h2 : R - v*b + c = B - q) (line : (1-v)*(R-c) = 2*(R-b))
    (hD1 : r - 1 < D - r) (hD2 : D - r < r + 1) (hZ : r - 1 < q) : False := by
  obtain ⟨b1,b2⟩ := abs_lt.mp hb
  obtain ⟨c1,c2⟩ := abs_lt.mp hc
  obtain ⟨v1,v2⟩ := abs_lt.mp hv
  have h3 := h.three
  have hs := h.sq
  have hR1 : r - 1 < R := by nlinarith [sq_nonneg b, sq_nonneg c]
  have hLZ : (D - r) * (q + v) = d := by rw [← hL]; linear_combination hq
  by_cases hn : ∃ n : ℤ, (n:ℝ) = r
  · obtain ⟨n,hn⟩ := hn
    obtain ⟨h4,_⟩ := h.integral hn
    have hD := near_integral hn hD1 hD2
    rw [hD] at hLZ hL
    have hv' : 2*r*v = -1 := by
      have : q = r + v := by linarith
      rw [this] at hLZ
      linear_combination hLZ - hs
    have hr0 : 0 < r := by linarith
    have e1 : (1+v)*R < 3 - v := by
      have := mul_lt_mul_of_pos_left (by linarith : -c < 1) (by linarith : 0 < 1-v)
      linarith
    have hR2 : 3.7 < R := by
      refine lt_of_pow_lt_pow_left₀ 2 hR0.le ?_
      have := mul_le_mul h4 h4 (by norm_num) hr0.le
      rw [hR]
      norm_num
      linarith [sq_nonneg b, sq_nonneg c]
    have hv2 : -(1/8) ≤ v := by
      by_contra! hx
      have := mul_lt_mul_of_pos_left hx (by linarith : 0 < 2*r)
      linarith
    have := mul_le_mul (by linarith : (7/8:ℝ) ≤ 1+v) hR2.le (by norm_num) (by linarith)
    linarith
  · have hL0 : (0:ℝ) < D - r := by linarith
    have hP : 0 < D₁ - r := by rw [← h1]; linarith
    have hid : ((B - q) + (2-v)*(D₁-r))^2 = 4*(1-v)*((D₁-r)^2 + d - 1) := by
      rw [← h1, ← h2]
      linear_combination 4*(1-v)*hR + ((1-v)*(R-c) - 2*(R-b))*line
    have q2 : 2*(D-r)*q = (D-r)^2 + d := by rw [← hL]; linear_combination hq
    have v2' : 2*(D-r)*v = d - (D-r)^2 := by rw [← hL]; linear_combination hq
    have key : (2*(D-r)*B - d - (D-r)^2 + (4*(D-r) - d + (D-r)^2)*(D₁-r))^2 =
        8*(D-r)*(2*(D-r) - d + (D-r)^2)*((D₁-r)^2 + d - 1) := by
      have e1 : 2*(D-r)*B - d - (D-r)^2 + (4*(D-r) - d + (D-r)^2)*(D₁-r) =
          2*(D-r)*((B - q) + (2-v)*(D₁-r)) := by
        linear_combination q2 + (D₁-r)*v2'
      have e2 : 2*(D-r) - d + (D-r)^2 = 2*(D-r)*(1-v) := by linear_combination v2'
      rw [e1, e2, mul_pow, hid]; ring
    have := conj (n := (d:ℤ)+1) (r := r) (by push_cast; rw [← hs]; ring) (h.nonsquare hn)
      ((2*MvPolynomial.X 0*MvPolynomial.X 2 - MvPolynomial.C (d:ℤ) - MvPolynomial.X 0^2 +
        (4*MvPolynomial.X 0 - MvPolynomial.C (d:ℤ) + MvPolynomial.X 0^2)*MvPolynomial.X 1)^2 -
        8*MvPolynomial.X 0*(2*MvPolynomial.X 0 - MvPolynomial.C (d:ℤ) + MvPolynomial.X 0^2)*
          (MvPolynomial.X 1^2 + MvPolynomial.C (d:ℤ) - 1))
      (D,-1) (D₁,-1) (B,0) (by simp; linear_combination key)
    simp at this
    have hd : (d:ℝ) = r^2 - 1 := by linarith
    set L' := (D:ℝ) + r with hL'e
    have hL' : 3*r - 1 < L' := by simp only [L']; linarith
    set P' := (D₁:ℝ) + r
    have hP' : 2*r < P' := by simp only [P']; linarith
    have hLp : 0 < L' := by linarith
    have hB : r - 1 < B := by
      have : |v*b| < 1 := by
        rw [abs_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (abs_nonneg _) hv hb.le
      linarith [(abs_lt.mp this).2]
    set v' := (d - L'^2)/(2*L') with hv'e
    set q' := (d + L'^2)/(2*L') with hq'e
    have ev : 2*L'*v' = d - L'^2 := by rw [hv'e]; field_simp
    have eq' : 2*L'*q' = d + L'^2 := by rw [hq'e]; field_simp
    have hid' : ((B - q') + (2-v')*P')^2 = 4*(1-v')*(P'^2 + d - 1) := by
      have hne : (2*L')^2 ≠ 0 := by positivity
      refine mul_left_cancel₀ hne ?_
      have e1 : 2*L'*((B - q') + (2-v')*P') = 2*L'*B - d - L'^2 + (4*L' - d + L'^2)*P' := by
        linear_combination -eq' - P'*ev
      have e2 : 2*L'*(1-v') = 2*L' - d + L'^2 := by linear_combination -ev
      calc _ = (2*L'*((B - q') + (2-v')*P'))^2 := by ring
        _ = 4*(2*L')*(2*L'*(1-v'))*(P'^2+d-1) := by rw [e1, e2]; linear_combination this
        _ = _ := by ring
    have hv4 : v' < -4 := by
      rw [hv'e, div_lt_iff₀ (by positivity)]
      suffices hsuf : d < L'*(L'-8) by linarith
      have hmul : ∀ x : ℝ, 8 ≤ x → x < L' → x*(x-8) ≤ L'*(L'-8) := fun x h1 h2 =>
        mul_le_mul h2.le (by linarith) (by linarith) hLp.le
      by_cases h11 : 11 ≤ d
      · have h12 : (11:ℝ) ≤ d := by exact_mod_cast h11
        have hr : 3.46 < r := by
          refine lt_of_pow_lt_pow_left₀ 2 h.pos.le ?_
          rw [hs]; norm_num; linarith
        have h13 := hmul (3*r-1) (by linarith) hL'
        have h14 := mul_pos (by linarith : 0 < r - 3.46) (by linarith : 0 < r - 0.3)
        rw [hd]
        linarith
      · have hbig := h.nine hn
        obtain ⟨m,hm⟩ := hpar
        have h910 : d = 9 ∨ d = 10 := by omega
        have r1 : 3.16 < r := by
          refine lt_of_pow_lt_pow_left₀ 2 h.pos.le ?_
          have : (9:ℝ) ≤ d := by exact_mod_cast hbig
          rw [hs]; norm_num; linarith
        have h5 : 5 < D := by exact_mod_cast (by linarith : (5:ℝ) < D)
        rcases h910 with h9 | h9
        · have h6 : (6:ℝ) ≤ D := by exact_mod_cast (by omega : 6 ≤ D)
          have h7 := hmul 9.16 (by norm_num) (by simp only [L']; linarith)
          rw [h9]
          norm_num at h7 ⊢
          linarith
        · have h6 : (7:ℝ) ≤ D := by exact_mod_cast (by omega : 7 ≤ D)
          have h7 := hmul 10.16 (by norm_num) (by simp only [L']; linarith)
          rw [h9]
          norm_num at h7 ⊢
          linarith
    have hqb : q' < 2*r + r - 1 := by
      rw [hq'e, div_lt_iff₀ (by positivity), hd]
      have hu : L' < 3*r + 1 := by simp only [L']; linarith
      -- `(L'-(3r-1))(L'-(3r-1)) + ... `: the quadratic is negative on the whole window
      have h1 : 0 ≤ (L' - (3*r-1))*(3*r + 1 - L') := mul_nonneg (by linarith) (by linarith)
      nlinarith only [h1, hL', h3]
    have h5 : (1-v')*P' < (B - q') + (2-v')*P' := by linarith
    have h6 : 0 < (1-v')*P' := mul_pos (by linarith) (by linarith)
    have h7 : ((1-v')*P')^2 < 4*(1-v')*(P'^2+d-1) := by
      rw [← hid']; exact pow_lt_pow_left₀ h5 h6.le two_ne_zero
    have h8 : (1-v')*((1-v')*P'^2) < (1-v')*(5*P'^2) := by
      have h11 : (2*r)^2 < P'^2 := pow_lt_pow_left₀ hP' (by linarith) two_ne_zero
      have : 4*(P'^2 + d - 1) < 5*P'^2 := by linarith
      have := mul_lt_mul_of_pos_left this (by linarith : 0 < 1-v')
      linarith
    have h9 := lt_of_mul_lt_mul_left h8 (by linarith : (0:ℝ) ≤ 1-v')
    have h10 : 0 < P'^2 := pow_pos (by linarith) 2
    have := mul_pos (by linarith : 0 < -4 - v') h10
    linarith

#print axioms shared
#print axioms opposite_other
#print axioms opposite_same

end ContactProofs.PaperA.Pair
