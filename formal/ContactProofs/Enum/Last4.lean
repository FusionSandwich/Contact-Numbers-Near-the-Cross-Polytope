/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.Rel4

/-! # The last graph with twelve labels in dimension four

Label `0` touches everything except `10` and `11`. The labels `4,5,6` and `1,2,3` are triangles,
joined by `7,8,9`. -/

namespace ContactProofs.Enum
open Next

/-- The final elimination: `a` is the weight of `4,9`, `p` of `0,11` and `x` of `4,10`. -/
theorem no_weights {a p x : ℝ} (ha : 0 < a) (h1 : a*p - 2*a - 2*p + 3 = 0)
    (h2 : p^2*(a^2-1) - 2*p^2 - 2*p*p*(a^2-1) + p*p - 2*p*(a^2-1) + p + p^2*(a^2-1) - 2*p^2
      - 2*p*(a^2-1) + p - 3*(a^2-1) + 3 = 0)
    (h3 : a^2*(a^2-1) - 2*a^2 + a*(a^2-1)*x + a*(a^2-1) + a*x + a + (a^2-1)^2*x^2
      - 2*(a^2-1)^2*x - 3*(a^2-1)^2 - (a^2-1)*x^2 - (a^2-1)*x - 2*x^2 + x + 3 = 0)
    (h4 : p^2*(a^2-1) - 2*p^2 - p*(a^2-1)*x - p*(a^2-1) + p*x + p + (a^2-1)*x^2 - (a^2-1)*x
      - 2*(a^2-1) - 2*x^2 + x + 3 = 0) : False := by
  have ha2 : a - 2 ≠ 0 := by
    intro h; have : a = 2 := by linarith
    subst this; linarith
  have hp : p = (2*a-3)/(a-2) := by rw [eq_div_iff ha2]; linarith
  have k1 : 11*a^4 - 40*a^3 + 30*a^2 + 30*a - 33 = 0 := by
    have : (11*a^4 - 40*a^3 + 30*a^2 + 30*a - 33) = -((a-2)^2 * (p^2*(a^2-1) - 2*p^2 - 2*p*p*(a^2-1) + p*p - 2*p*(a^2-1) + p
        + p^2*(a^2-1) - 2*p^2 - 2*p*(a^2-1) + p - 3*(a^2-1) + 3)) := by
      rw [hp]; field_simp; ring
    rw [this, h2]; ring
  have k2 : a^2*x^2 - 2*a^2*x - 2*a^2 + a*x + a - 3*x^2 + 3*x + 3 = 0 := by
    have : a^2 * (a^2*x^2 - 2*a^2*x - 2*a^2 + a*x + a - 3*x^2 + 3*x + 3) = 0 := by linear_combination h3
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  have k3 : a^4*x^2 - 3*a^4*x - 4*a^3*x^2 + 11*a^3*x + 3*a^3 + a^2*x^2 - 4*a^2*x - 8*a^2 + 12*a*x^2 - 22*a*x + 2*a - 12*x^2 + 20*x + 5 = 0 := by
    have : (a^4*x^2 - 3*a^4*x - 4*a^3*x^2 + 11*a^3*x + 3*a^3 + a^2*x^2 - 4*a^2*x - 8*a^2 + 12*a*x^2 - 22*a*x + 2*a - 12*x^2 + 20*x + 5) = (a-2)^2 * (p^2*(a^2-1) - 2*p^2 - p*(a^2-1)*x - p*(a^2-1) + p*x + p
        + (a^2-1)*x^2 - (a^2-1)*x - 2*(a^2-1) - 2*x^2 + x + 3) := by
      rw [hp]; field_simp; ring
    rw [this, h4]; ring
  have : (37836 : ℝ) = 0 := by
    linear_combination (-695041523*a^3 + 1434923641*a^2 + 365671794*a - 1322582631) * ((-a^10*x + a^10 + 6*a^9*x - 3*a^9 - a^8*x - 19*a^8 - 62*a^7*x + 96*a^7 + 117*a^6*x - 72*a^6 + 122*a^5*x - 309*a^5 - 535*a^4*x + 635*a^4 + 294*a^3*x - 108*a^3 + 564*a^2*x - 749*a^2 - 792*a*x + 756*a + 288*x - 228) * k2 + (a^8*x - 2*a^7*x - a^7 - 11*a^6*x + 6*a^6 + 26*a^5*x - 8*a^5 + 31*a^4*x - 13*a^4 - 102*a^3*x + 37*a^3 + 3*a^2*x - 18*a^2 + 126*a*x - 12*a - 72*x + 9) * k3) + (-126371186*a^11 + 243662773*a^10 + 2595543446*a^9 - 8178387317*a^8 - 5989786400*a^7 + 45333157619*a^6 - 27590336736*a^5 - 74652878346*a^4 + 98127271288*a^3 + 8503374738*a^2 - 63875276778*a + 25610007981) * k1
  norm_num at this

/-- The graph. -/
def g4 : ℕ := 0x80f0471039203a403c804c6052a061c08b809540a620c01

set_option maxHeartbeats 8000000 in
theorem dead_g4 : Dead 4 12 (row g4) := by
  intro p hl hs
  have z : ∀ i j : Fin 12, (row g4 i).testBit j = false → dist (p i) (p j) ^ 2 = 1 :=
    fun i j h => zero_of hl hs h
  have l : ∀ i j : Fin 12, i ≠ j ∧ (row g4 i).testBit j = true → 0 < dist (p i) (p j) ^ 2 - 1 :=
    fun i j h => by have := long_of hs h; linarith
  obtain ⟨w, hw⟩ : ∃ w : Fin 12 → Fin 12 → ℝ, ∀ i j, w i j = dist (p i) (p j) ^ 2 - 1 :=
    ⟨_, fun _ _ => rfl⟩
  have e : ∀ i j : Fin 12, dist (p i) (p j) ^ 2 = 1 + w i j := fun i j => by rw [hw]; ring
  have wc : ∀ i j, w i j = w j i := fun i j => by rw [hw, hw, dist_comm]
  have a1 := rel_side (p := p) (Q := 0) (P := 11) (R := 5) (S := 6) (T := 4) (U := 9) hl (by decide)
    (e 0 11) (z 0 5 (by decide +kernel)) (z 0 6 (by decide +kernel)) (z 0 4 (by decide +kernel)) (z 0 9 (by decide +kernel)) (z 11 5 (by decide +kernel)) (z 11 6 (by decide +kernel)) (z 11 4 (by decide +kernel)) (z 11 9 (by decide +kernel)) (z 5 6 (by decide +kernel)) (z 5 4 (by decide +kernel)) (z 5 9 (by decide +kernel)) (z 6 4 (by decide +kernel)) (z 6 9 (by decide +kernel)) (e 4 9)
  have a2 := rel_side (p := p) (Q := 0) (P := 11) (R := 4) (S := 6) (T := 5) (U := 8) hl (by decide)
    (e 0 11) (z 0 4 (by decide +kernel)) (z 0 6 (by decide +kernel)) (z 0 5 (by decide +kernel)) (z 0 8 (by decide +kernel)) (z 11 4 (by decide +kernel)) (z 11 6 (by decide +kernel)) (z 11 5 (by decide +kernel)) (z 11 8 (by decide +kernel)) (z 4 6 (by decide +kernel)) (z 4 5 (by decide +kernel)) (z 4 8 (by decide +kernel)) (z 6 5 (by decide +kernel)) (z 6 8 (by decide +kernel)) (e 5 8)
  have a3 := rel_side (p := p) (Q := 0) (P := 11) (R := 4) (S := 5) (T := 6) (U := 7) hl (by decide)
    (e 0 11) (z 0 4 (by decide +kernel)) (z 0 5 (by decide +kernel)) (z 0 6 (by decide +kernel)) (z 0 7 (by decide +kernel)) (z 11 4 (by decide +kernel)) (z 11 5 (by decide +kernel)) (z 11 6 (by decide +kernel)) (z 11 7 (by decide +kernel)) (z 4 5 (by decide +kernel)) (z 4 6 (by decide +kernel)) (z 4 7 (by decide +kernel)) (z 5 6 (by decide +kernel)) (z 5 7 (by decide +kernel)) (e 6 7)
  have b1 := rel_side (p := p) (Q := 0) (P := 10) (R := 2) (S := 3) (T := 1) (U := 9) hl (by decide)
    (e 0 10) (z 0 2 (by decide +kernel)) (z 0 3 (by decide +kernel)) (z 0 1 (by decide +kernel)) (z 0 9 (by decide +kernel)) (z 10 2 (by decide +kernel)) (z 10 3 (by decide +kernel)) (z 10 1 (by decide +kernel)) (z 10 9 (by decide +kernel)) (z 2 3 (by decide +kernel)) (z 2 1 (by decide +kernel)) (z 2 9 (by decide +kernel)) (z 3 1 (by decide +kernel)) (z 3 9 (by decide +kernel)) (e 1 9)
  have b2 := rel_side (p := p) (Q := 0) (P := 10) (R := 1) (S := 3) (T := 2) (U := 8) hl (by decide)
    (e 0 10) (z 0 1 (by decide +kernel)) (z 0 3 (by decide +kernel)) (z 0 2 (by decide +kernel)) (z 0 8 (by decide +kernel)) (z 10 1 (by decide +kernel)) (z 10 3 (by decide +kernel)) (z 10 2 (by decide +kernel)) (z 10 8 (by decide +kernel)) (z 1 3 (by decide +kernel)) (z 1 2 (by decide +kernel)) (z 1 8 (by decide +kernel)) (z 3 2 (by decide +kernel)) (z 3 8 (by decide +kernel)) (e 2 8)
  have b3 := rel_side (p := p) (Q := 0) (P := 10) (R := 1) (S := 2) (T := 3) (U := 7) hl (by decide)
    (e 0 10) (z 0 1 (by decide +kernel)) (z 0 2 (by decide +kernel)) (z 0 3 (by decide +kernel)) (z 0 7 (by decide +kernel)) (z 10 1 (by decide +kernel)) (z 10 2 (by decide +kernel)) (z 10 3 (by decide +kernel)) (z 10 7 (by decide +kernel)) (z 1 2 (by decide +kernel)) (z 1 3 (by decide +kernel)) (z 1 7 (by decide +kernel)) (z 2 3 (by decide +kernel)) (z 2 7 (by decide +kernel)) (e 3 7)
  have c12 := rel_apex (p := p) (Q := 0) (P := 11) (R := 6) (S := 5) (T := 4) (U := 9) (V := 8) hl (by decide)
    (z 0 6 (by decide +kernel)) (z 0 5 (by decide +kernel)) (z 0 4 (by decide +kernel)) (z 0 9 (by decide +kernel)) (z 0 8 (by decide +kernel)) (z 6 5 (by decide +kernel)) (z 6 4 (by decide +kernel)) (z 6 9 (by decide +kernel)) (z 6 8 (by decide +kernel)) (z 5 4 (by decide +kernel)) (z 5 9 (by decide +kernel)) (e 5 8) (e 4 9) (z 4 8 (by decide +kernel)) (e 9 8) (e 11 0) (z 11 6 (by decide +kernel)) (z 11 5 (by decide +kernel)) (z 11 4 (by decide +kernel)) (z 11 9 (by decide +kernel)) (z 11 8 (by decide +kernel))
  have c13 := rel_apex (p := p) (Q := 0) (P := 11) (R := 5) (S := 6) (T := 4) (U := 9) (V := 7) hl (by decide)
    (z 0 5 (by decide +kernel)) (z 0 6 (by decide +kernel)) (z 0 4 (by decide +kernel)) (z 0 9 (by decide +kernel)) (z 0 7 (by decide +kernel)) (z 5 6 (by decide +kernel)) (z 5 4 (by decide +kernel)) (z 5 9 (by decide +kernel)) (z 5 7 (by decide +kernel)) (z 6 4 (by decide +kernel)) (z 6 9 (by decide +kernel)) (e 6 7) (e 4 9) (z 4 7 (by decide +kernel)) (e 9 7) (e 11 0) (z 11 5 (by decide +kernel)) (z 11 6 (by decide +kernel)) (z 11 4 (by decide +kernel)) (z 11 9 (by decide +kernel)) (z 11 7 (by decide +kernel))
  have c23 := rel_apex (p := p) (Q := 0) (P := 11) (R := 4) (S := 6) (T := 5) (U := 8) (V := 7) hl (by decide)
    (z 0 4 (by decide +kernel)) (z 0 6 (by decide +kernel)) (z 0 5 (by decide +kernel)) (z 0 8 (by decide +kernel)) (z 0 7 (by decide +kernel)) (z 4 6 (by decide +kernel)) (z 4 5 (by decide +kernel)) (z 4 8 (by decide +kernel)) (z 4 7 (by decide +kernel)) (z 6 5 (by decide +kernel)) (z 6 8 (by decide +kernel)) (e 6 7) (e 5 8) (z 5 7 (by decide +kernel)) (e 8 7) (e 11 0) (z 11 4 (by decide +kernel)) (z 11 6 (by decide +kernel)) (z 11 5 (by decide +kernel)) (z 11 8 (by decide +kernel)) (z 11 7 (by decide +kernel))
  have d12 := rel_apex (p := p) (Q := 0) (P := 10) (R := 3) (S := 2) (T := 1) (U := 9) (V := 8) hl (by decide)
    (z 0 3 (by decide +kernel)) (z 0 2 (by decide +kernel)) (z 0 1 (by decide +kernel)) (z 0 9 (by decide +kernel)) (z 0 8 (by decide +kernel)) (z 3 2 (by decide +kernel)) (z 3 1 (by decide +kernel)) (z 3 9 (by decide +kernel)) (z 3 8 (by decide +kernel)) (z 2 1 (by decide +kernel)) (z 2 9 (by decide +kernel)) (e 2 8) (e 1 9) (z 1 8 (by decide +kernel)) (e 9 8) (e 10 0) (z 10 3 (by decide +kernel)) (z 10 2 (by decide +kernel)) (z 10 1 (by decide +kernel)) (z 10 9 (by decide +kernel)) (z 10 8 (by decide +kernel))
  have d13 := rel_apex (p := p) (Q := 0) (P := 10) (R := 2) (S := 3) (T := 1) (U := 9) (V := 7) hl (by decide)
    (z 0 2 (by decide +kernel)) (z 0 3 (by decide +kernel)) (z 0 1 (by decide +kernel)) (z 0 9 (by decide +kernel)) (z 0 7 (by decide +kernel)) (z 2 3 (by decide +kernel)) (z 2 1 (by decide +kernel)) (z 2 9 (by decide +kernel)) (z 2 7 (by decide +kernel)) (z 3 1 (by decide +kernel)) (z 3 9 (by decide +kernel)) (e 3 7) (e 1 9) (z 1 7 (by decide +kernel)) (e 9 7) (e 10 0) (z 10 2 (by decide +kernel)) (z 10 3 (by decide +kernel)) (z 10 1 (by decide +kernel)) (z 10 9 (by decide +kernel)) (z 10 7 (by decide +kernel))
  have d23 := rel_apex (p := p) (Q := 0) (P := 10) (R := 1) (S := 3) (T := 2) (U := 8) (V := 7) hl (by decide)
    (z 0 1 (by decide +kernel)) (z 0 3 (by decide +kernel)) (z 0 2 (by decide +kernel)) (z 0 8 (by decide +kernel)) (z 0 7 (by decide +kernel)) (z 1 3 (by decide +kernel)) (z 1 2 (by decide +kernel)) (z 1 8 (by decide +kernel)) (z 1 7 (by decide +kernel)) (z 3 2 (by decide +kernel)) (z 3 8 (by decide +kernel)) (e 3 7) (e 2 8) (z 2 7 (by decide +kernel)) (e 8 7) (e 10 0) (z 10 1 (by decide +kernel)) (z 10 3 (by decide +kernel)) (z 10 2 (by decide +kernel)) (z 10 8 (by decide +kernel)) (z 10 7 (by decide +kernel))
  have P : ∀ i j : Fin 12, i ≠ j ∧ (row g4 i).testBit j = true → 0 < w i j :=
    fun i j h => by rw [hw]; exact l i j h
  have side : ∀ {a p : ℝ}, 0 < a → 0 < p → -2*(a + 1)*(p + 1)*(a*p - 2*a - 2*p + 3) = 0 →
      a*p - 2*a - 2*p + 3 = 0 := fun {a p} ha hp h =>
    (mul_eq_zero.1 h).resolve_left (by
      have : 0 < (a + 1) * (p + 1) := by positivity
      intro h; nlinarith)
  have same : ∀ {a b p : ℝ}, a*p - 2*a - 2*p + 3 = 0 → b*p - 2*b - 2*p + 3 = 0 → a = b :=
    fun {a b p} h k => by
      have hp : p - 2 ≠ 0 := fun h' => by
        have : p = 2 := by linarith
        subst this; linarith
      exact mul_right_cancel₀ hp (by linear_combination h - k)
  have top : ∀ {a b p u : ℝ}, 0 < a → 0 < p → -(a + 1)*(p + 1)*(-a*b - a + b + u + 1) = 0 →
      a = b → u = a^2 - 1 := fun {a b p u} ha hp h e => by
    subst e
    have := (mul_eq_zero.1 h).resolve_left (by
      have : 0 < (a + 1) * (p + 1) := by positivity
      intro h; nlinarith)
    linear_combination this
  replace a1 := side (P 4 9 (by decide +kernel)) (P 0 11 (by decide +kernel)) (by linear_combination a1)
  replace a2 := side (P 5 8 (by decide +kernel)) (P 0 11 (by decide +kernel)) (by linear_combination a2)
  replace a3 := side (P 6 7 (by decide +kernel)) (P 0 11 (by decide +kernel)) (by linear_combination a3)
  replace b1 := side (P 1 9 (by decide +kernel)) (P 0 10 (by decide +kernel)) (by linear_combination b1)
  replace b2 := side (P 2 8 (by decide +kernel)) (P 0 10 (by decide +kernel)) (by linear_combination b2)
  replace b3 := side (P 3 7 (by decide +kernel)) (P 0 10 (by decide +kernel)) (by linear_combination b3)
  have a12 := same a1 a2
  have a13 := same a1 a3
  have b12 := same b1 b2
  have b13 := same b1 b3
  rw [wc 11 0] at c12 c13 c23
  rw [wc 10 0] at d12 d13 d23
  have ab : w 4 9 = w 1 9 := by
    have h : w 9 8 = w 4 9 ^ 2 - 1 := top (P 4 9 (by decide +kernel)) (P 0 11 (by decide +kernel)) (by linear_combination c12) a12
    have k : w 9 8 = w 1 9 ^ 2 - 1 := top (P 1 9 (by decide +kernel)) (P 0 10 (by decide +kernel)) (by linear_combination d12) b12
    have h1 := P 4 9 (by decide +kernel)
    have h2 := P 1 9 (by decide +kernel)
    nlinarith
  have pq : w 0 10 = w 0 11 := by
    have h2 := P 4 9 (by decide +kernel)
    have h3 : w 4 9 - 2 ≠ 0 := fun h' => by
      have : w 4 9 = 2 := by linarith
      rw [this] at a1; linarith
    rw [← ab] at b1
    exact mul_left_cancel₀ h3 (by linear_combination b1 - a1)
  have pa := P 4 9 (by decide +kernel)
  have pp := P 0 11 (by decide +kernel)
  have v98 : dist (p 9) (p 8) ^ 2 = 1 + (w 4 9 ^ 2 - 1) := by
    have h : w 9 8 = w 4 9 ^ 2 - 1 := top (P 4 9 (by decide +kernel)) pp (by linear_combination c12) a12
    rw [e 9 8, h]
  have v97 : dist (p 9) (p 7) ^ 2 = 1 + (w 4 9 ^ 2 - 1) := by
    have h : w 9 7 = w 4 9 ^ 2 - 1 := top (P 4 9 (by decide +kernel)) pp (by linear_combination c13) a13
    rw [e 9 7, h]
  have v87 : dist (p 8) (p 7) ^ 2 = 1 + (w 4 9 ^ 2 - 1) := by
    have h : w 8 7 = w 5 8 ^ 2 - 1 := top (P 5 8 (by decide +kernel)) pp (by linear_combination c23) (a12.symm.trans a13)
    rw [e 8 7, h, a12]
  have q0 : dist (p 0) (p 10) ^ 2 = 1 + w 0 11 := by rw [e 0 10, pq]
  have r1 := rel_three (p := p) (Q := 0) (P := 11) (D := 10) (U := 9) (V := 8) (Z := 7) hl (by decide)
    (e 0 11) q0 (z 0 9 (by decide +kernel)) (z 0 8 (by decide +kernel)) (z 0 7 (by decide +kernel)) (z 11 10 (by decide +kernel)) (z 11 9 (by decide +kernel)) (z 11 8 (by decide +kernel)) (z 11 7 (by decide +kernel)) (z 10 9 (by decide +kernel)) (z 10 8 (by decide +kernel)) (z 10 7 (by decide +kernel)) v98 v97 v87
  have r2 := rel_out (p := p) (T := 4) (D := 10) (P := 11) (U := 9) (V := 8) (Z := 7) hl (by decide)
    (e 4 10) (z 4 11 (by decide +kernel)) (e 4 9) (z 4 8 (by decide +kernel)) (z 4 7 (by decide +kernel)) (z 10 11 (by decide +kernel)) (z 10 9 (by decide +kernel)) (z 10 8 (by decide +kernel)) (z 10 7 (by decide +kernel)) (z 11 9 (by decide +kernel)) (z 11 8 (by decide +kernel)) (z 11 7 (by decide +kernel)) v98 v97 v87
  have r3 := rel_in (p := p) (Q := 0) (T := 4) (Y := 1) (V := 8) (Z := 7) (D := 10) hl (by decide)
    (z 0 4 (by decide +kernel)) (z 0 1 (by decide +kernel)) (z 0 8 (by decide +kernel)) (z 0 7 (by decide +kernel)) q0 (z 4 1 (by decide +kernel)) (z 4 8 (by decide +kernel)) (z 4 7 (by decide +kernel)) (e 4 10) (z 1 8 (by decide +kernel)) (z 1 7 (by decide +kernel)) (z 1 10 (by decide +kernel)) v87 (z 8 10 (by decide +kernel)) (z 7 10 (by decide +kernel))
  have px := P 4 10 (by decide +kernel)
  have cut : ∀ {t : ℝ}, -2*((w 4 9 ^ 2 - 1) + 1) * t = 0 → t = 0 := fun {t} h =>
    (mul_eq_zero.1 h).resolve_left (by have : 0 < w 4 9 ^ 2 := by positivity
                                       intro h; nlinarith)
  exact no_weights (a := w 4 9) (p := w 0 11) (x := w 4 10) pa a1
    (cut (by linear_combination r1)) (cut (by linear_combination r2))
    (cut (by linear_combination r3))

end ContactProofs.Enum
