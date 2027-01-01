/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.Three

/-! # Seven points of `ℝ³`

`c, e` touch, `o, a, b` touch both of them, `p` touches `o, a`, `q` touches `o, b`, and `p, q`
touch. Seven such points are never separated. -/

open Finset Classical
open scoped RealInnerProductSpace
namespace ContactProofs.Enum
open Next

/-- The determinant with two vectors `c,e` at sixty degrees. -/
def det (c e x : E 3) : ℝ :=
  x 0 * (c 1 * e 2 - c 2 * e 1) - x 1 * (c 0 * e 2 - c 2 * e 0) + x 2 * (c 0 * e 1 - c 1 * e 0)

theorem inner_three (x y : E 3) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]

theorem det_mul (c e x y : E 3) : det c e x * det c e y =
    ⟪x, y⟫ * (⟪c, c⟫ * ⟪e, e⟫ - ⟪c, e⟫ ^ 2) - ⟪x, c⟫ * (⟪y, c⟫ * ⟪e, e⟫ - ⟪y, e⟫ * ⟪c, e⟫) +
      ⟪x, e⟫ * (⟪y, c⟫ * ⟪c, e⟫ - ⟪y, e⟫ * ⟪c, c⟫) := by
  simp only [inner_three, det]; ring

/-- Inner products at a common point of contact. -/
theorem inner_of {o x y : E 3} {r s t : ℝ} (hx : dist x o ^ 2 = r) (hy : dist y o ^ 2 = s)
    (hxy : dist x y ^ 2 = t) : ⟪x - o, y - o⟫ = (r + s - t) / 2 := by
  have h := real_inner_sub_sub_self (x - o) (y - o)
  rw [sub_sub_sub_cancel_right] at h
  simp only [real_inner_self_eq_norm_sq, ← dist_eq_norm] at h
  rw [hx, hy, hxy] at h; linarith

section seven
variable {c e o a b p q : E 3}

/-- One side of the figure: `z = |a-o|²`, `w` the sum of the two products of `p`. -/
theorem side (hco : dist c o = 1) (heo : dist e o = 1) (hce : dist c e = 1)
    (hac : dist a c = 1) (hae : dist a e = 1) (hao : 1 ≤ dist a o)
    (hpo : dist p o = 1) (hpa : dist p a = 1) (hpc : 1 ≤ dist p c) (hpe : 1 ≤ dist p e) :
    ∃ z w : ℝ, z = dist a o ^ 2 ∧ w = ⟪p - o, c - o⟫ + ⟪p - o, e - o⟫ ∧ 1 ≤ z ∧ w ≤ 1 ∧
      det (c-o) (e-o) (a-o) ^ 2 = 3 / 4 * (z * (1 - z / 3)) ∧
      det (c-o) (e-o) (p-o) * det (c-o) (e-o) (a-o) = 3 / 4 * (z * (1 / 2 - w / 3)) ∧
      3 / 4 * (2 * w - 4 / 3 * w ^ 2) ≤ det (c-o) (e-o) (p-o) ^ 2 := by
  have sq1 : ∀ {x y : E 3}, dist x y = 1 → dist x y ^ 2 = 1 := fun h => by rw [h]; norm_num
  have cc : ⟪c - o, c - o⟫ = 1 := by rw [inner_of (sq1 hco) (sq1 hco) (t := 0) (by simp)]; norm_num
  have ee : ⟪e - o, e - o⟫ = 1 := by rw [inner_of (sq1 heo) (sq1 heo) (t := 0) (by simp)]; norm_num
  have ce : ⟪c - o, e - o⟫ = 1 / 2 := by rw [inner_of (sq1 hco) (sq1 heo) (sq1 hce)]; norm_num
  have pp : ⟪p - o, p - o⟫ = 1 := by rw [inner_of (sq1 hpo) (sq1 hpo) (t := 0) (by simp)]; norm_num
  have aa : ⟪a - o, a - o⟫ = dist a o ^ 2 := by rw [inner_of rfl rfl (t := 0) (by simp)]; ring
  have ac : ⟪a - o, c - o⟫ = dist a o ^ 2 / 2 := by rw [inner_of rfl (sq1 hco) (sq1 hac)]; ring
  have ae : ⟪a - o, e - o⟫ = dist a o ^ 2 / 2 := by rw [inner_of rfl (sq1 heo) (sq1 hae)]; ring
  have pa : ⟪p - o, a - o⟫ = dist a o ^ 2 / 2 := by rw [inner_of (sq1 hpo) rfl (sq1 hpa)]; ring
  have pc : ⟪p - o, c - o⟫ ≤ 1 / 2 := by
    rw [inner_of (sq1 hpo) (sq1 hco) rfl]; have := one_le_pow₀ hpc (n := 2); linarith
  have pe : ⟪p - o, e - o⟫ ≤ 1 / 2 := by
    rw [inner_of (sq1 hpo) (sq1 heo) rfl]; have := one_le_pow₀ hpe (n := 2); linarith
  refine ⟨_, _, rfl, rfl, one_le_pow₀ hao, by linarith, ?_, ?_, ?_⟩
  · rw [pow_two, det_mul, cc, ee, ce, aa, ac, ae]; ring
  · rw [det_mul, cc, ee, ce, pa, ac, ae]; ring
  · rw [pow_two (det _ _ _), det_mul, cc, ee, ce, pp]
    nlinarith [mul_nonneg (sub_nonneg.2 pc) (sub_nonneg.2 pe)]

theorem height {z w P A : ℝ} (hz : 1 ≤ z) (hw : w ≤ 1) (h1 : A ^ 2 = 3 / 4 * (z * (1 - z / 3)))
    (h2 : P * A = 3 / 4 * (z * (1 / 2 - w / 3))) (h3 : 3 / 4 * (2 * w - 4 / 3 * w ^ 2) ≤ P ^ 2) :
    3 / 16 < P ^ 2 ∧ 0 < P * A ∧ z < 3 := by
  have hPA : 0 < P * A := by rw [h2]; have : 0 < 1 / 2 - w / 3 := by linarith
                             positivity
  have hA : 0 < A ^ 2 := by
    have : A ≠ 0 := by rintro rfl; simp at hPA
    positivity
  have hz3 : z < 3 := by
    by_contra h; push Not at h
    have : z * (1 - z / 3) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  refine ⟨?_, hPA, hz3⟩
  by_cases hw6 : w ≤ 1 / 6
  · have e : P ^ 2 * (1 - z / 3) = 3 / 4 * (z * (1 / 2 - w / 3) ^ 2) := by
      have : (P * A) ^ 2 = P ^ 2 * A ^ 2 := by ring
      rw [h1, h2] at this
      have hz0 : (3 / 4 * z) ≠ 0 := by positivity
      apply mul_left_cancel₀ hz0; linarith
    have g : (4 / 9 : ℝ) ^ 2 ≤ (1 / 2 - w / 3) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    by_contra hcon; push Not at hcon
    have h5 : 0 < 1 - z / 3 := by linarith
    have : P ^ 2 * (1 - z / 3) ≤ 3 / 16 * (1 - z / 3) := mul_le_mul_of_nonneg_right hcon h5.le
    nlinarith
  · push Not at hw6
    nlinarith

/-- On one side the nearer vertex is too close. -/
theorem nearer {z t Q A B x : ℝ} (hzt : z < t) (hz : 1 ≤ z) (hx : x ≤ 1)
    (ht : t < 3)
    (h1 : A ^ 2 = 3 / 4 * (z * (1 - z / 3))) (h2 : B ^ 2 = 3 / 4 * (t * (1 - t / 3)))
    (h3 : Q * B = 3 / 4 * (t * (1 / 2 - x / 3))) (hs : 0 < Q * A) :
    3 / 4 * (z * (1 / 2 - x / 3)) < Q * A := by
  have hk : 0 < 1 / 2 - x / 3 := by linarith
  have e : Q ^ 2 * (1 - t / 3) = 3 / 4 * (t * (1 / 2 - x / 3) ^ 2) := by
    have : (Q * B) ^ 2 = Q ^ 2 * B ^ 2 := by ring
    rw [h2, h3] at this
    have hz0 : (3 / 4 * t) ≠ 0 := by have : 0 < t := by linarith
                                     positivity
    apply mul_left_cancel₀ hz0; linarith
  have hQ : 0 < Q ^ 2 := by
    have : Q ≠ 0 := by rintro rfl; simp at hs
    positivity
  have h5 : 0 < 1 - t / 3 := by linarith
  refine lt_of_pow_lt_pow_left₀ 2 hs.le ?_
  rw [mul_pow Q A, h1]
  -- compare after multiplying by `t (1 - t/3)`
  have h6 : (3 / 4 * (z * (1 / 2 - x / 3))) ^ 2 * (1 - t / 3) <
      Q ^ 2 * (3 / 4 * (z * (1 - z / 3))) * (1 - t / 3) := by
    have r : Q ^ 2 * (3 / 4 * (z * (1 - z / 3))) * (1 - t / 3) =
        (3 / 4) ^ 2 * (1 / 2 - x / 3) ^ 2 * (z * (1 - z / 3) * t) := by
      linear_combination (3 / 4 * (z * (1 - z / 3))) * e
    have l : (3 / 4 * (z * (1 / 2 - x / 3))) ^ 2 * (1 - t / 3) =
        (3 / 4) ^ 2 * (1 / 2 - x / 3) ^ 2 * (z * (1 - t / 3) * z) := by ring
    rw [l, r]
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    have : z * (1 - z / 3) * t - z * (1 - t / 3) * z = z * (t - z) := by ring
    nlinarith [mul_pos (by linarith : 0 < z) (sub_pos.2 hzt)]
  exact lt_of_mul_lt_mul_right h6 h5.le

theorem sixty (hco : dist c o = 1) (heo : dist e o = 1) (hce : dist c e = 1) :
    ⟪c - o, c - o⟫ = 1 ∧ ⟪e - o, e - o⟫ = 1 ∧ ⟪c - o, e - o⟫ = 1 / 2 := by
  have sq1 : ∀ {x y : E 3}, dist x y = 1 → dist x y ^ 2 = 1 := fun h => by rw [h]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [inner_of (sq1 hco) (sq1 hco) (t := 0) (by simp)]; norm_num
  · rw [inner_of (sq1 heo) (sq1 heo) (t := 0) (by simp)]; norm_num
  · rw [inner_of (sq1 hco) (sq1 heo) (sq1 hce)]; norm_num

theorem narrow (hco : dist c o = 1) (heo : dist e o = 1) (hce : dist c e = 1)
    (hpq : dist p q = 1) :
    (det (c-o) (e-o) (p-o) - det (c-o) (e-o) (q-o)) ^ 2 ≤ 3 / 4 := by
  obtain ⟨cc, ee, ce⟩ := sixty hco heo hce
  have l : det (c-o) (e-o) (p-o) - det (c-o) (e-o) (q-o) = det (c-o) (e-o) (p-q) := by
    simp only [det, PiLp.sub_apply]; ring
  have pq : ⟪p - q, p - q⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, hpq]; norm_num
  rw [l, pow_two, det_mul, cc, ee, ce, pq]
  generalize ⟪p - q, c - o⟫ = u
  generalize ⟪p - q, e - o⟫ = v
  nlinarith [sq_nonneg (u - v / 2), sq_nonneg v]

theorem same_place (hco : dist c o = 1) (heo : dist e o = 1) (hce : dist c e = 1)
    (hac : dist a c = 1) (hae : dist a e = 1) (hbc : dist b c = 1) (hbe : dist b e = 1)
    (hd : det (c-o) (e-o) (a-o) = det (c-o) (e-o) (b-o)) (hr : dist a o ^ 2 = dist b o ^ 2) :
    a = b := by
  obtain ⟨cc, ee, ce⟩ := sixty hco heo hce
  have sq1 : ∀ {x y : E 3}, dist x y = 1 → dist x y ^ 2 = 1 := fun h => by rw [h]; norm_num
  have ac : ⟪a - o, c - o⟫ = dist a o ^ 2 / 2 := by rw [inner_of rfl (sq1 hco) (sq1 hac)]; ring
  have ae : ⟪a - o, e - o⟫ = dist a o ^ 2 / 2 := by rw [inner_of rfl (sq1 heo) (sq1 hae)]; ring
  have bc : ⟪b - o, c - o⟫ = dist b o ^ 2 / 2 := by rw [inner_of rfl (sq1 hco) (sq1 hbc)]; ring
  have be : ⟪b - o, e - o⟫ = dist b o ^ 2 / 2 := by rw [inner_of rfl (sq1 heo) (sq1 hbe)]; ring
  have l : det (c-o) (e-o) (a-b) = 0 := by
    have : det (c-o) (e-o) (a-b) = det (c-o) (e-o) (a-o) - det (c-o) (e-o) (b-o) := by
      simp only [det, PiLp.sub_apply]; ring
    rw [this, hd, sub_self]
  have e0 : a - b = (a - o) - (b - o) := (sub_sub_sub_cancel_right a b o).symm
  have h1 : ⟪a - b, c - o⟫ = 0 := by rw [e0, inner_sub_left, ac, bc, hr, sub_self]
  have h2 : ⟪a - b, e - o⟫ = 0 := by rw [e0, inner_sub_left, ae, be, hr, sub_self]
  have := det_mul (c-o) (e-o) (a-b) (a-b)
  rw [l, h1, h2, cc, ee, ce] at this
  have h0 : ⟪a - b, a - b⟫ = 0 := by linarith
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h0)

theorem final {z t w x A B P Q : ℝ} (z1 : 1 ≤ z) (t1 : 1 ≤ t) (w1 : w ≤ 1) (x1 : x ≤ 1)
    (A2 : A ^ 2 = 3 / 4 * (z * (1 - z / 3))) (B2 : B ^ 2 = 3 / 4 * (t * (1 - t / 3)))
    (PA : P * A = 3 / 4 * (z * (1 / 2 - w / 3))) (QB : Q * B = 3 / 4 * (t * (1 / 2 - x / 3)))
    (P2 : 3 / 4 * (2 * w - 4 / 3 * w ^ 2) ≤ P ^ 2) (Q2 : 3 / 4 * (2 * x - 4 / 3 * x ^ 2) ≤ Q ^ 2)
    (hQA : Q * A ≤ 3 / 4 * (z * (1 / 2 - x / 3))) (hPB : P * B ≤ 3 / 4 * (t * (1 / 2 - w / 3)))
    (diff : (P - Q) ^ 2 ≤ 3 / 4) (same : A = B → z = t → False) : False := by
  obtain ⟨hP, hPA, z3⟩ := height z1 w1 A2 PA P2
  obtain ⟨hQ, hQB, t3⟩ := height t1 x1 B2 QB Q2
  rcases lt_trichotomy (P * Q) 0 with h | h | h
  · nlinarith [sq_nonneg (P + Q)]
  · rcases mul_eq_zero.1 h with h | h <;> subst h
    · norm_num at hP
    · norm_num at hQ
  · have hQA0 : 0 < Q * A := by
      have : 0 < P ^ 2 * (Q * A) := by nlinarith [mul_pos h hPA]
      exact (mul_pos_iff_of_pos_left (by linarith)).1 this
    have hPB0 : 0 < P * B := by
      have : 0 < Q ^ 2 * (P * B) := by nlinarith [mul_pos h hQB]
      exact (mul_pos_iff_of_pos_left (by linarith)).1 this
    rcases lt_trichotomy z t with l | l | l
    · exact absurd (nearer l z1 x1 t3 A2 B2 QB hQA0) (not_lt.2 hQA)
    · subst l
      refine same ?_ rfl
      have hAB : A ^ 2 = B ^ 2 := A2.trans B2.symm
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hAB with h' | h'
      · exact h'
      · rw [h'] at hQA0; exfalso; linarith
    · exact absurd (nearer l t1 w1 z3 B2 A2 PA hPB0) (not_lt.2 hPB)


/-- A separated point on the unit sphere of `o` is not too near to `u`. -/
theorem mix {u v : E 3} (hco : dist c o = 1) (heo : dist e o = 1) (hce : dist c e = 1)
    (huc : dist u c = 1) (hue : dist u e = 1) (hvo : dist v o = 1) (hvu : 1 ≤ dist v u) :
    det (c-o) (e-o) (v-o) * det (c-o) (e-o) (u-o) ≤
      3 / 4 * (dist u o ^ 2 * (1 / 2 - (⟪v - o, c - o⟫ + ⟪v - o, e - o⟫) / 3)) := by
  have sq1 : ∀ {x y : E 3}, dist x y = 1 → dist x y ^ 2 = 1 := fun h => by rw [h]; norm_num
  have cc : ⟪c - o, c - o⟫ = 1 := by rw [inner_of (sq1 hco) (sq1 hco) (t := 0) (by simp)]; norm_num
  have ee : ⟪e - o, e - o⟫ = 1 := by rw [inner_of (sq1 heo) (sq1 heo) (t := 0) (by simp)]; norm_num
  have ce : ⟪c - o, e - o⟫ = 1 / 2 := by rw [inner_of (sq1 hco) (sq1 heo) (sq1 hce)]; norm_num
  have uc : ⟪u - o, c - o⟫ = dist u o ^ 2 / 2 := by rw [inner_of rfl (sq1 hco) (sq1 huc)]; ring
  have ue : ⟪u - o, e - o⟫ = dist u o ^ 2 / 2 := by rw [inner_of rfl (sq1 heo) (sq1 hue)]; ring
  have vu : ⟪v - o, u - o⟫ ≤ dist u o ^ 2 / 2 := by
    rw [inner_of (sq1 hvo) rfl rfl]
    have := one_le_pow₀ hvu (n := 2)
    linarith
  rw [det_mul, cc, ee, ce, uc, ue]; linarith

theorem seven_points (hco : dist c o = 1) (heo : dist e o = 1) (hce : dist c e = 1)
    (hac : dist a c = 1) (hae : dist a e = 1) (hbc : dist b c = 1) (hbe : dist b e = 1)
    (hao : 1 ≤ dist a o) (hbo : 1 ≤ dist b o) (hab : a ≠ b)
    (hpo : dist p o = 1) (hpa : dist p a = 1) (hpc : 1 ≤ dist p c) (hpe : 1 ≤ dist p e)
    (hqo : dist q o = 1) (hqb : dist q b = 1) (hqc : 1 ≤ dist q c) (hqe : 1 ≤ dist q e)
    (hpq : dist p q = 1) (hpb : 1 ≤ dist p b) (hqa : 1 ≤ dist q a) : False := by
  have sq1 : ∀ {x y : E 3}, dist x y = 1 → dist x y ^ 2 = 1 := fun h => by rw [h]; norm_num
  have cc : ⟪c - o, c - o⟫ = 1 := by rw [inner_of (sq1 hco) (sq1 hco) (t := 0) (by simp)]; norm_num
  have ee : ⟪e - o, e - o⟫ = 1 := by rw [inner_of (sq1 heo) (sq1 heo) (t := 0) (by simp)]; norm_num
  have ce : ⟪c - o, e - o⟫ = 1 / 2 := by rw [inner_of (sq1 hco) (sq1 heo) (sq1 hce)]; norm_num
  obtain ⟨z, w, hz, hw, hz1, w1, A2, PA, P2⟩ := side hco heo hce hac hae hao hpo hpa hpc hpe
  obtain ⟨t, x, ht, hx, ht1, x1, B2, QB, Q2⟩ := side hco heo hce hbc hbe hbo hqo hqb hqc hqe
  have hQA := mix hco heo hce hac hae hqo hqa
  have hPB := mix hco heo hce hbc hbe hpo hpb
  rw [← hz, ← hx] at hQA
  rw [← ht, ← hw] at hPB
  exact final hz1 ht1 w1 x1 A2 B2 PA QB P2 Q2 hQA hPB (narrow hco heo hce hpq)
    (fun hd hr => hab (same_place hco heo hce hac hae hbc hbe hd (hz ▸ ht ▸ hr)))

end seven
end ContactProofs.Enum
