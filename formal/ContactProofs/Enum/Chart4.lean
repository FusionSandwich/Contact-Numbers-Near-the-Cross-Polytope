/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.Weights4

/-! # Coordinates from five mutually touching points in dimension four

The coordinates of a point are its five weights divided by one plus their sum. -/

open Finset
namespace ContactProofs.Enum
open Next

variable {n : ℕ} {p : Fin n → E 4}

/-- The five labels touch each other. -/
def Clique (p : Fin n → E 4) (a b c d e : Fin n) : Prop :=
  wt p a b = 0 ∧ wt p a c = 0 ∧ wt p a d = 0 ∧ wt p a e = 0 ∧ wt p b c = 0 ∧ wt p b d = 0 ∧
    wt p b e = 0 ∧ wt p c d = 0 ∧ wt p c e = 0 ∧ wt p d e = 0

/-- The coordinates. -/
structure Chart (p : Fin n → E 4) (a b c d e x : Fin n) (α β γ δ ε : ℝ) : Prop where
  pos : 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ 0 ≤ δ ∧ 0 ≤ ε
  zero : (wt p x a = 0 → α = 0) ∧ (wt p x b = 0 → β = 0) ∧ (wt p x c = 0 → γ = 0) ∧
    (wt p x d = 0 → δ = 0) ∧ (wt p x e = 0 → ε = 0)
  sum : α + β + γ + δ + ε < 1
  sq : α^2 + β^2 + γ^2 + δ^2 + ε^2 = 1/5 + (1 - α - β - γ - δ - ε)^2
  both : ∀ y α' β' γ' δ' ε', wt p x y = 0 →
    (∃ s, 0 < s ∧ α' = wt p y a * s ∧ β' = wt p y b * s ∧ γ' = wt p y c * s ∧ δ' = wt p y d * s ∧
      ε' = wt p y e * s ∧ s * (1 + wt p y a + wt p y b + wt p y c + wt p y d + wt p y e) = 1) →
    α*α' + β*β' + γ*γ' + δ*δ' + ε*ε' = 1/5
  scale : ∃ s, 0 < s ∧ α = wt p x a * s ∧ β = wt p x b * s ∧ γ = wt p x c * s ∧ δ = wt p x d * s ∧
      ε = wt p x e * s ∧ s * (1 + wt p x a + wt p x b + wt p x c + wt p x d + wt p x e) = 1

theorem chart (hl : Layout p) {a b c d e x : Fin n} (hK : Clique p a b c d e)
    (hx : x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d ∧ x ≠ e) :
    ∃ α β γ δ ε, Chart p a b c d e x α β γ δ ε := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := hK
  have hinj : Function.Injective ![a, b, c, d, e, x] := by
    have l1 := ne_of_wt k1; have l2 := ne_of_wt k2; have l3 := ne_of_wt k3; have l4 := ne_of_wt k4
    have l5 := ne_of_wt k5; have l6 := ne_of_wt k6; have l7 := ne_of_wt k7; have l8 := ne_of_wt k8
    have l9 := ne_of_wt k9; have l10 := ne_of_wt k10
    obtain ⟨s1, s2, s3, s4, s5⟩ := hx
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp at h; simp_all)
  obtain ⟨f, c', ⟨i, hi⟩, hsum, h⟩ := rows hl _ hinj
  have hh : ∀ y, wt p y a * f 0 + wt p y b * f 1 + wt p y c * f 2 + wt p y d * f 3 +
      wt p y e * f 4 + wt p y x * f 5 = -c' := fun y => by
    have := h y; rw [Fin.sum_univ_six] at this; exact this
  rw [Fin.sum_univ_six] at hsum
  have ra := hh a; have rb := hh b; have rc := hh c; have rd := hh d; have re := hh e
  have rx := hh x
  rw [wt_self, k1, k2, k3, k4, wt_comm a x] at ra
  rw [wt_self, wt_comm b a, k1, k5, k6, k7, wt_comm b x] at rb
  rw [wt_self, wt_comm c a, wt_comm c b, k2, k5, k8, k9, wt_comm c x] at rc
  rw [wt_self, wt_comm d a, wt_comm d b, wt_comm d c, k3, k6, k8, k10, wt_comm d x] at rd
  rw [wt_self, wt_comm e a, wt_comm e b, wt_comm e c, wt_comm e d, k4, k7, k9, k10, wt_comm e x] at re
  rw [wt_self] at rx
  have f0 : f 0 = c' + wt p x a * f 5 := by linarith
  have f1 : f 1 = c' + wt p x b * f 5 := by linarith
  have f2 : f 2 = c' + wt p x c * f 5 := by linarith
  have f3 : f 3 = c' + wt p x d * f 5 := by linarith
  have f4 : f 4 = c' + wt p x e * f 5 := by linarith
  have h5 : f 5 ≠ 0 := by
    intro h5
    rw [h5, mul_zero, add_zero] at f0 f1 f2 f3 f4
    have hc : c' = 0 := by linarith
    refine hi ?_
    fin_cases i
    exacts [f0.trans hc, f1.trans hc, f2.trans hc, f3.trans hc, f4.trans hc, h5]
  have n1 := wt_nonneg hl hx.1; have n2 := wt_nonneg hl hx.2.1; have n3 := wt_nonneg hl hx.2.2.1
  have n4 := wt_nonneg hl hx.2.2.2.1; have n5 := wt_nonneg hl hx.2.2.2.2
  rw [f0, f1, f2, f3, f4] at hsum rx
  have hy' : ∀ y, wt p x y = 0 → 5 * (wt p y a * wt p x a + wt p y b * wt p x b + wt p y c * wt p x c +
      wt p y d * wt p x d + wt p y e * wt p x e) =
      (1 + wt p x a + wt p x b + wt p x c + wt p x d + wt p x e) *
      (1 + wt p y a + wt p y b + wt p y c + wt p y d + wt p y e) := by
    intro y hy
    have := hh y
    rw [wt_comm y x, hy, f0, f1, f2, f3, f4] at this
    refine mul_right_cancel₀ h5 ?_
    linear_combination 5 * this - (1 + wt p y a + wt p y b + wt p y c + wt p y d + wt p y e) * hsum
  have hsq : 5 * (wt p x a ^ 2 + wt p x b ^ 2 + wt p x c ^ 2 + wt p x d ^ 2 + wt p x e ^ 2) =
      5 + (1 + wt p x a + wt p x b + wt p x c + wt p x d + wt p x e) ^ 2 := by
    refine mul_right_cancel₀ h5 ?_
    linear_combination 5 * rx - (1 + wt p x a + wt p x b + wt p x c + wt p x d + wt p x e) * hsum
  have hS : 0 < 1 + wt p x a + wt p x b + wt p x c + wt p x d + wt p x e := by linarith
  obtain ⟨s, hs⟩ : ∃ s, s = (1 + wt p x a + wt p x b + wt p x c + wt p x d + wt p x e)⁻¹ := ⟨_, rfl⟩
  have s0 : 0 < s := hs ▸ inv_pos.2 hS
  have s1 : s * (1 + wt p x a + wt p x b + wt p x c + wt p x d + wt p x e) = 1 := hs ▸ inv_mul_cancel₀ hS.ne'
  refine ⟨wt p x a*s, wt p x b*s, wt p x c*s, wt p x d*s, wt p x e*s, ⟨by positivity, by positivity, by positivity, by positivity,
    by positivity⟩, ⟨fun h => by rw [h, zero_mul], fun h => by rw [h, zero_mul],
      fun h => by rw [h, zero_mul], fun h => by rw [h, zero_mul], fun h => by rw [h, zero_mul]⟩,
      by nlinarith [s1, s0], ?_, ?_,
      ⟨s, s0, rfl, rfl, rfl, rfl, rfl, s1⟩⟩
  · have e' : 1 - wt p x a*s - wt p x b*s - wt p x c*s - wt p x d*s - wt p x e*s = s := by linear_combination -s1
    rw [e']
    linear_combination (1/5) * s^2 * hsq + (1/5) * (s * (1 + wt p x a + wt p x b + wt p x c + wt p x d + wt p x e) + 1) * s1
  · rintro y α' β' γ' δ' ε' hy ⟨t, t0, rfl, rfl, rfl, rfl, rfl, t1⟩
    linear_combination (1/5) * s * t * hy' y hy + (1/5) * s1 *
      (t * (1 + wt p y a + wt p y b + wt p y c + wt p y d + wt p y e)) + (1/5) * t1

/-- The product rule for two touching points. -/
theorem Chart.mul {a b c d e x y : Fin n} {α β γ δ ε α' β' γ' δ' ε' : ℝ}
    (h : Chart p a b c d e x α β γ δ ε) (h' : Chart p a b c d e y α' β' γ' δ' ε')
    (hxy : wt p x y = 0) : α*α' + β*β' + γ*γ' + δ*δ' + ε*ε' = 1/5 := h.both y _ _ _ _ _ hxy h'.scale

theorem alg0 {x y b c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b) (hc : 0 ≤ c) (h1 : x + y < 1)
    (h2 : b + c < 1/2) (q1 : (b + c)/2 - b*c = 1/10) (q2 : (1 - x)*(1 - y) = 2/5)
    (q3 : x*b + y*c = 1/5) : False := by
  have b5 : b ≤ 1/5 := by linarith [mul_nonneg hc (by linarith : 0 ≤ 1/2 - b)]
  have c5 : c ≤ 1/5 := by linarith [mul_nonneg hb (by linarith : 0 ≤ 1/2 - c)]
  have b6 : x ≤ 3/5 := by linarith [mul_nonneg hy (by linarith : 0 ≤ 1 - x)]
  have c6 : y ≤ 3/5 := by linarith [mul_nonneg hx (by linarith : 0 ≤ 1 - y)]
  have hs : b + c ≤ 7/25 := by linarith [mul_nonneg hc (by linarith : 0 ≤ 1/5 - b)]
  linarith [mul_le_mul_of_nonneg_right b6 hb, mul_le_mul_of_nonneg_right c6 hc]

theorem alg1 {g t v b w : ℝ} (hg : 0 ≤ g) (hb : 0 ≤ b) (h1 : 0 ≤ 2/3 - w) (h2 : 0 ≤ t)
    (h3 : 0 ≤ 1 - t) (q1 : (1 - g)*(1 - t) = 2/5) (q2 : (2/3 - v)*(2/3 - 4/9*t) = 8/45)
    (q3 : (2/3 - b)*(2/3 - w) = 8/45) (q5 : t*w = 1/5) (q6 : g*v + t*(4/9*t) = 1/5) : False := by
  have b1 : w ≤ 2/5 := by linarith [mul_nonneg hb h1]
  have b2 : 1/2 ≤ t := by linarith [mul_nonneg h2 (by linarith : 0 ≤ 2/5 - w)]
  have b3 : t ≤ 3/5 := by linarith [mul_nonneg hg h3]
  have e3 : (3/5 - t)*(2/3*(2/3 - 4/9*t) - 8/45) = (1/5 - 4/9*t^2)*(1 - t)*(2/3 - 4/9*t) := by
    linear_combination (2/3*(2/3 - 4/9*t) - 8/45)*q1 + g*(1 - t)*q2 + (1 - t)*(2/3 - 4/9*t)*q6
  obtain ⟨u, rfl⟩ : ∃ u, t = 1/2 + u := ⟨t - 1/2, by ring⟩
  have u0 : 0 ≤ u := by linarith
  have u1 : 0 ≤ 1/10 - u := by linarith
  have k1 := mul_nonneg u0 u1
  have k2 := mul_nonneg k1 u0
  have k3 := mul_nonneg k2 u0
  have k4 := mul_nonneg (mul_nonneg u0 u0) u0
  have P : -8 + 10*u + 60*u^2 - 100*u^3 + 200*u^4 = 0 := by linear_combination 2025/2*e3
  linarith

/-! ## Impossible patterns. The digits give the coordinates that may be nonzero. -/

variable {a b c d e x y z u : Fin n}

/-- Missing `e`; missing `d,e`; missing `b,c`; missing `b,c,d`. -/
theorem pattern0 (hl : Layout p) (hK : Clique p a b c d e)
    (hx : x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d ∧ x ≠ e) (hy : y ≠ a ∧ y ≠ b ∧ y ≠ c ∧ y ≠ d ∧ y ≠ e)
    (hz : z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ≠ d ∧ z ≠ e) (hu : u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ u ≠ d ∧ u ≠ e)
    (x1 : wt p x a = 0 ∧ wt p x b = 0 ∧ wt p x c = 0 ∧ wt p x d = 0)
    (y1 : wt p y a = 0 ∧ wt p y b = 0 ∧ wt p y c = 0)
    (z1 : wt p z a = 0 ∧ wt p z d = 0 ∧ wt p z e = 0) (u1 : wt p u a = 0 ∧ wt p u e = 0)
    (hxy : wt p x y = 0) (hyu : wt p y u = 0) (hzu : wt p z u = 0) : False := by
  obtain ⟨α1, β1, γ1, δ1, ε1, X⟩ := chart hl hK hx
  obtain ⟨α2, β2, γ2, δ2, ε2, Y⟩ := chart hl hK hy
  obtain ⟨α3, β3, γ3, δ3, ε3, Z⟩ := chart hl hK hz
  obtain ⟨α4, β4, γ4, δ4, ε4, U⟩ := chart hl hK hu
  have m1 := X.mul Y hxy; have m2 := Y.mul U hyu; have m3 := Z.mul U hzu
  have sx := X.sq; have sy := Y.sq; have sz := Z.sq; have su := U.sq
  have pz := Z.pos; have pu := U.pos
  have tz := Z.sum; have tu := U.sum
  obtain rfl := X.zero.1 x1.1; obtain rfl := X.zero.2.1 x1.2.1; obtain rfl := X.zero.2.2.1 x1.2.2.1
  obtain rfl := X.zero.2.2.2.1 x1.2.2.2
  obtain rfl := Y.zero.1 y1.1; obtain rfl := Y.zero.2.1 y1.2.1; obtain rfl := Y.zero.2.2.1 y1.2.2
  obtain rfl := Z.zero.1 z1.1; obtain rfl := Z.zero.2.2.2.1 z1.2.1; obtain rfl := Z.zero.2.2.2.2 z1.2.2
  obtain rfl := U.zero.1 u1.1; obtain rfl := U.zero.2.2.2.2 u1.2
  clear X Y Z U
  obtain rfl : ε1 = 3/5 := by linarith
  obtain rfl : ε2 = 1/3 := by linarith
  obtain rfl : δ2 = 2/5 := by linarith
  obtain rfl : δ4 = 1/2 := by linarith
  obtain ⟨-, b3, c3, -⟩ := pz
  obtain ⟨-, b4, c4, -⟩ := pu
  have q1 : (β4 + γ4)/2 - β4*γ4 = 1/10 := by linarith
  have q2 : (1 - β3)*(1 - γ3) = 2/5 := by linarith
  exact alg0 b3 c3 b4 c4 (by linarith) (by linarith) q1 q2 (by linarith)

/-- Missing `e`; missing `d`; missing `d,e`. -/
theorem pattern2 (hl : Layout p) (hK : Clique p a b c d e)
    (hx : x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d ∧ x ≠ e) (hy : y ≠ a ∧ y ≠ b ∧ y ≠ c ∧ y ≠ d ∧ y ≠ e)
    (hz : z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ≠ d ∧ z ≠ e)
    (x1 : wt p x a = 0 ∧ wt p x b = 0 ∧ wt p x c = 0 ∧ wt p x d = 0)
    (y1 : wt p y a = 0 ∧ wt p y b = 0 ∧ wt p y c = 0 ∧ wt p y e = 0)
    (z1 : wt p z a = 0 ∧ wt p z b = 0 ∧ wt p z c = 0)
    (hxz : wt p x z = 0) (hyz : wt p y z = 0) : False := by
  obtain ⟨α1, β1, γ1, δ1, ε1, X⟩ := chart hl hK hx
  obtain ⟨α2, β2, γ2, δ2, ε2, Y⟩ := chart hl hK hy
  obtain ⟨α3, β3, γ3, δ3, ε3, Z⟩ := chart hl hK hz
  have m1 := X.mul Z hxz; have m2 := Y.mul Z hyz
  have sx := X.sq; have sy := Y.sq; have sz := Z.sq
  obtain rfl := X.zero.1 x1.1; obtain rfl := X.zero.2.1 x1.2.1; obtain rfl := X.zero.2.2.1 x1.2.2.1
  obtain rfl := X.zero.2.2.2.1 x1.2.2.2
  obtain rfl := Y.zero.1 y1.1; obtain rfl := Y.zero.2.1 y1.2.1; obtain rfl := Y.zero.2.2.1 y1.2.2.1
  obtain rfl := Y.zero.2.2.2.2 y1.2.2.2
  obtain rfl := Z.zero.1 z1.1; obtain rfl := Z.zero.2.1 z1.2.1; obtain rfl := Z.zero.2.2.1 z1.2.2
  clear X Y Z
  obtain rfl : ε1 = 3/5 := by linarith
  obtain rfl : δ2 = 3/5 := by linarith
  obtain rfl : ε3 = 1/3 := by linarith
  obtain rfl : δ3 = 1/3 := by linarith
  norm_num at sz

/-- Missing `e`; missing `d,e`; missing `c,d`; missing `b,c`. -/
theorem pattern3 (hl : Layout p) (hK : Clique p a b c d e)
    (hx : x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d ∧ x ≠ e) (hy : y ≠ a ∧ y ≠ b ∧ y ≠ c ∧ y ≠ d ∧ y ≠ e)
    (hz : z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ≠ d ∧ z ≠ e) (hu : u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ u ≠ d ∧ u ≠ e)
    (x1 : wt p x a = 0 ∧ wt p x b = 0 ∧ wt p x c = 0 ∧ wt p x d = 0)
    (y1 : wt p y a = 0 ∧ wt p y b = 0 ∧ wt p y c = 0)
    (z1 : wt p z a = 0 ∧ wt p z b = 0 ∧ wt p z e = 0) (u1 : wt p u a = 0 ∧ wt p u d = 0 ∧ wt p u e = 0)
    (hxy : wt p x y = 0) (hyz : wt p y z = 0) (hzu : wt p z u = 0) : False := by
  obtain ⟨α1, β1, γ1, δ1, ε1, X⟩ := chart hl hK hx
  obtain ⟨α2, β2, γ2, δ2, ε2, Y⟩ := chart hl hK hy
  obtain ⟨α3, β3, γ3, δ3, ε3, Z⟩ := chart hl hK hz
  obtain ⟨α4, β4, γ4, δ4, ε4, U⟩ := chart hl hK hu
  have m1 := X.mul Y hxy; have m2 := Y.mul Z hyz; have m3 := Z.mul U hzu
  have sx := X.sq; have sy := Y.sq; have sz := Z.sq; have su := U.sq
  obtain rfl := X.zero.1 x1.1; obtain rfl := X.zero.2.1 x1.2.1; obtain rfl := X.zero.2.2.1 x1.2.2.1
  obtain rfl := X.zero.2.2.2.1 x1.2.2.2
  obtain rfl := Y.zero.1 y1.1; obtain rfl := Y.zero.2.1 y1.2.1; obtain rfl := Y.zero.2.2.1 y1.2.2
  obtain rfl := Z.zero.1 z1.1; obtain rfl := Z.zero.2.1 z1.2.1; obtain rfl := Z.zero.2.2.2.2 z1.2.2
  obtain rfl := U.zero.1 u1.1; obtain rfl := U.zero.2.2.2.1 u1.2.1; obtain rfl := U.zero.2.2.2.2 u1.2.2
  clear X Y Z U
  obtain rfl : ε1 = 3/5 := by linarith
  obtain rfl : ε2 = 1/3 := by linarith
  obtain rfl : δ2 = 2/5 := by linarith
  obtain rfl : δ3 = 1/2 := by linarith
  obtain rfl : γ3 = 1/5 := by linarith
  obtain rfl : γ4 = 1 := by linarith
  linarith

/-- Missing `e`; missing `c,d`; missing `c,d,e`; missing `b,d,e`. -/
theorem pattern1 (hl : Layout p) (hK : Clique p a b c d e)
    (hx : x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d ∧ x ≠ e) (hy : y ≠ a ∧ y ≠ b ∧ y ≠ c ∧ y ≠ d ∧ y ≠ e)
    (hz : z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ≠ d ∧ z ≠ e) (hu : u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ u ≠ d ∧ u ≠ e)
    (x1 : wt p x a = 0 ∧ wt p x b = 0 ∧ wt p x c = 0 ∧ wt p x d = 0)
    (y1 : wt p y a = 0 ∧ wt p y b = 0 ∧ wt p y e = 0)
    (z1 : wt p z a = 0 ∧ wt p z b = 0) (u1 : wt p u a = 0 ∧ wt p u c = 0)
    (hxz : wt p x z = 0) (hxu : wt p x u = 0) (hyz : wt p y z = 0) (hyu : wt p y u = 0)
    (hzu : wt p z u = 0) : False := by
  obtain ⟨α1, β1, γ1, δ1, ε1, X⟩ := chart hl hK hx
  obtain ⟨α2, β2, γ2, δ2, ε2, Y⟩ := chart hl hK hy
  obtain ⟨α3, β3, γ3, δ3, ε3, Z⟩ := chart hl hK hz
  obtain ⟨α4, β4, γ4, δ4, ε4, U⟩ := chart hl hK hu
  have m1 := X.mul Z hxz; have m2 := X.mul U hxu; have m3 := Y.mul Z hyz
  have m4 := Y.mul U hyu; have m5 := Z.mul U hzu
  have sx := X.sq; have sy := Y.sq; have sz := Z.sq; have su := U.sq
  have ty := Y.sum; have tz := Z.sum; have tu := U.sum
  have py := Y.pos; have pz := Z.pos; have pu := U.pos
  have tz := Z.sum; have tu := U.sum
  obtain rfl := X.zero.1 x1.1; obtain rfl := X.zero.2.1 x1.2.1; obtain rfl := X.zero.2.2.1 x1.2.2.1
  obtain rfl := X.zero.2.2.2.1 x1.2.2.2
  obtain rfl := Y.zero.1 y1.1; obtain rfl := Y.zero.2.1 y1.2.1; obtain rfl := Y.zero.2.2.2.2 y1.2.2
  obtain rfl := Z.zero.1 z1.1; obtain rfl := Z.zero.2.1 z1.2
  obtain rfl := U.zero.1 u1.1; obtain rfl := U.zero.2.2.1 u1.2
  clear X Y Z U
  obtain rfl : ε1 = 3/5 := by linarith
  obtain rfl : ε3 = 1/3 := by linarith
  obtain rfl : ε4 = 1/3 := by linarith
  obtain ⟨-, -, c2, d2, -⟩ := py
  obtain ⟨-, -, c3, d3, -⟩ := pz
  obtain ⟨-, b4, -, d4, -⟩ := pu
  have q1 : (1 - γ2)*(1 - δ2) = 2/5 := by linarith
  have q2 : (2/3 - γ3)*(2/3 - δ3) = 8/45 := by linarith
  have q3 : (2/3 - β4)*(2/3 - δ4) = 8/45 := by linarith
  have q4 : δ3*δ4 = 4/45 := by linarith
  have q5 : δ2*δ4 = 1/5 := by linarith
  have q6 : γ2*γ3 + δ2*δ3 = 1/5 := by linarith
  have q7 : δ3 = 4/9*δ2 := by linear_combination 5*δ2*q4 - 5*δ3*q5
  subst q7
  exact alg1 c2 b4 (by linarith) (by linarith) (by linarith) q1 q2 q3 q5 q6

end ContactProofs.Enum
