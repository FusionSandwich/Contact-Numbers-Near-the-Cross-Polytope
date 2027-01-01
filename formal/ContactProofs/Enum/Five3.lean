/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.Three2

/-! # The five graphs left by the searches in dimension three -/

open Finset Classical
open scoped RealInnerProductSpace
namespace ContactProofs.Enum
open Next

variable {x y b a c : E 3}

theorem inner_half {o u v : E 3} (hu : dist u o = 1) (hv : dist v o = 1) (h : dist u v = 1) :
    ⟪u - o, v - o⟫ = 1 / 2 := by
  rw [inner_of (r := 1) (s := 1) (t := 1) (by rw [hu]; norm_num) (by rw [hv]; norm_num)
    (by rw [h]; norm_num)]; norm_num

theorem inner_one {o u : E 3} (hu : dist u o = 1) : ⟪u - o, u - o⟫ = 1 := by
  rw [inner_of (r := 1) (s := 1) (t := 0) (by rw [hu]; norm_num) (by rw [hu]; norm_num)
    (by simp)]; norm_num

/-- Two points touching the same three touching points are symmetric. -/
theorem reflect (hyx : dist y x = 1) (hbx : dist b x = 1) (hyb : dist y b = 1)
    (hax : dist a x = 1) (hay : dist a y = 1) (hab : dist a b = 1)
    (hcx : dist c x = 1) (hcy : dist c y = 1) (hcb : dist c b = 1) (hac : a ≠ c) :
    c - x = (2 / 3 : ℝ) • ((y - x) + (b - x)) - (a - x) := by
  have yy := inner_one hyx; have bb := inner_one hbx; have aa := inner_one hax
  have cc := inner_one hcx; have yb := inner_half hyx hbx hyb
  have ay := inner_half hax hyx hay; have ab := inner_half hax hbx hab
  have cy := inner_half hcx hyx hcy; have cb := inner_half hcx hbx hcb
  have Da := det_mul (y-x) (b-x) (a-x) (a-x)
  have Dc := det_mul (y-x) (b-x) (c-x) (c-x)
  have Dm := det_mul (y-x) (b-x) (a-x) (c-x)
  rw [yy, bb, yb, aa, ay, ab] at Da
  rw [yy, bb, yb, cc, cy, cb] at Dc
  rw [yy, bb, yb, ay, ab, cy, cb] at Dm
  have hne : det (y-x) (b-x) (a-x) ≠ det (y-x) (b-x) (c-x) := fun h =>
    hac (same_place hyx hbx hyb hay hab hcy hcb h (by rw [hax, hcx]))
  have hs : det (y-x) (b-x) (a-x) = - det (y-x) (b-x) (c-x) :=
    (mul_self_eq_mul_self_iff.1 (Da.trans Dc.symm)).resolve_left hne
  have ac : ⟪a - x, c - x⟫ = -1 / 3 := by
    rw [hs, neg_mul, Dc] at Dm; linarith
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
  simp only [inner_three, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at *
  linear_combination cc + 4/9 * yy + 4/9 * bb + aa + 8/9 * yb - 4/3 * ay - 4/3 * ab - 4/3 * cy -
    4/3 * cb + 2 * ac

/-- Six points on the circle around a contact, each touching the next. -/
theorem six_ring {u : Fin 6 → E 3} (hu : Function.Injective u) (hyx : dist y x = 1)
    (hx : ∀ i, dist (u i) x = 1) (hy : ∀ i, dist (u i) y = 1)
    (h : ∀ i : Fin 5, dist (u i.succ) (u i.castSucc) = 1) (h5 : 1 ≤ dist (u 5) (u 0)) : False := by
  have go : ∀ i j k : Fin 6, i ≠ k → dist (u j) (u i) = 1 → dist (u k) (u j) = 1 →
      u k - x = (2 / 3 : ℝ) • ((y - x) + (u j - x)) - (u i - x) := fun i j k hik h1 h2 =>
    reflect hyx (hx j) (by rw [dist_comm]; exact hy j) (hx i) (hy i) (by rw [dist_comm]; exact h1)
      (hx k) (hy k) h2 (hu.ne hik)
  have e2 := go 0 1 2 (by decide) (h 0) (h 1)
  have e3 := go 1 2 3 (by decide) (h 1) (h 2)
  have e4 := go 2 3 4 (by decide) (h 2) (h 3)
  have e5 := go 3 4 5 (by decide) (h 3) (h 4)
  have yy := inner_one hyx; have aa := inner_one (hx 0); have bb := inner_one (hx 1)
  have ya := inner_half (hx 0) hyx (hy 0); have yb := inner_half (hx 1) hyx (hy 1)
  have ab := inner_half (hx 1) (hx 0) (h 0)
  have hd : ⟪u 5 - u 0, u 5 - u 0⟫ = 1 / 81 := by
    rw [← sub_sub_sub_cancel_right (u 5) (u 0) x, e5, e4, e3, e2]
    simp only [inner_three, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at *
    linear_combination (16 * yy + 121 * bb + 9 * aa - 88 * yb + 24 * ya - 66 * ab) / 6561
  rw [real_inner_self_eq_norm_sq, ← dist_eq_norm] at hd
  nlinarith

/-- Four caps on a unit tetrahedron have no common contact. -/
theorem four_caps {p : Fin 4 → E 3} {q : Fin 4 → E 3} {z : E 3}
    (hp : ∀ i j, i ≠ j → dist (p i) (p j) = 1)
    (hq : ∀ i j, i ≠ j → dist (q i) (p j) = 1) (hne : ∀ i, q i ≠ p i)
    (hz : ∀ i, dist z (q i) = 1) : False := by
  have go : ∀ i j k l : Fin 4, l ≠ i → l ≠ j → l ≠ k → i ≠ j → i ≠ k → j ≠ k →
      q l - p i = (2 / 3 : ℝ) • ((p j - p i) + (p k - p i)) - (p l - p i) :=
    fun i j k l li lj lk ij ik jk => reflect (hp j i ij.symm) (hp k i ik.symm) (hp j k jk) (hp l i li) (hp l j lj)
      (hp l k lk) (hq l i li) (hq l j lj) (hq l k lk) (hne l).symm
  have q3 := go 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have q2 := go 0 1 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have q1 := go 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have q0 := go 1 2 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have aa := inner_one (hp 1 0 (by decide)); have bb := inner_one (hp 2 0 (by decide))
  have cc := inner_one (hp 3 0 (by decide))
  have ab := inner_half (hp 1 0 (by decide)) (hp 2 0 (by decide)) (hp 1 2 (by decide))
  have ac := inner_half (hp 1 0 (by decide)) (hp 3 0 (by decide)) (hp 1 3 (by decide))
  have bc := inner_half (hp 2 0 (by decide)) (hp 3 0 (by decide)) (hp 2 3 (by decide))
  have sq : ∀ i, ⟪z - q i, z - q i⟫ = 1 := fun i => by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, hz]; norm_num
  have r : ∀ i j, z - q i = (z - p 0) - ((q i - p j) + (p j - p 0)) := fun i j => by abel
  have z0 := sq 0; have z1 := sq 1; have z2 := sq 2; have z3 := sq 3
  rw [r 0 1, q0] at z0
  rw [r 1 0, q1] at z1
  rw [r 2 0, q2] at z2
  rw [r 3 0, q3] at z3
  have pos : 0 ≤ ⟪(4:ℝ) • (z - p 0) - ((p 1 - p 0) + (p 2 - p 0) + (p 3 - p 0)),
      (4:ℝ) • (z - p 0) - ((p 1 - p 0) + (p 2 - p 0) + (p 3 - p 0))⟫ := real_inner_self_nonneg
  have e : ⟪(4:ℝ) • (z - p 0) - ((p 1 - p 0) + (p 2 - p 0) + (p 3 - p 0)),
      (4:ℝ) • (z - p 0) - ((p 1 - p 0) + (p 2 - p 0) + (p 3 - p 0))⟫ = -2 / 3 := by
    simp only [inner_three, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at *
    linear_combination 4 * (z0 + z1 + z2 + z3) - 25 / 3 * (aa + bb + cc) + 50 / 9 * (ab + ac + bc)
  linarith

/-- Two points with a common path of five contacts and a square of common contacts. -/
theorem path_square {u : Fin 5 → E 3} {r s : E 3} (hu : Function.Injective u)
    (hyx : dist y x = 1) (hx : ∀ i, dist (u i) x = 1) (hy : ∀ i, dist (u i) y = 1)
    (h : ∀ i : Fin 4, dist (u i.succ) (u i.castSucc) = 1)
    (hrx : dist r x = 1) (hry : 1 < dist r y) (hsx : 1 ≤ dist s x) (hsy : dist s y = 1)
    (hrs : dist r s = 1) (r0 : dist r (u 0) = 1) (r4 : dist r (u 4) = 1)
    (s0 : dist s (u 0) = 1) (s4 : dist s (u 4) = 1) : False := by
  have go : ∀ i j k : Fin 5, i ≠ k → dist (u j) (u i) = 1 → dist (u k) (u j) = 1 →
      u k - x = (2 / 3 : ℝ) • ((y - x) + (u j - x)) - (u i - x) := fun i j k hik h1 h2 =>
    reflect hyx (hx j) (by rw [dist_comm]; exact hy j) (hx i) (hy i) (by rw [dist_comm]; exact h1)
      (hx k) (hy k) h2 (hu.ne hik)
  have e2 := go 0 1 2 (by decide) (h 0) (h 1)
  have e3 := go 1 2 3 (by decide) (h 1) (h 2)
  have e4 := go 2 3 4 (by decide) (h 2) (h 3)
  have yy := inner_one hyx; have aa := inner_one (hx 0); have bb := inner_one (hx 1)
  have ya := inner_half (hx 0) hyx (hy 0); have yb := inner_half (hx 1) hyx (hy 1)
  have ab := inner_half (hx 1) (hx 0) (h 0)
  have yv := inner_half (hx 4) hyx (hy 4)
  have vv := inner_one (hx 4)
  have va : ⟪u 4 - x, u 0 - x⟫ = 11 / 27 := by
    rw [e4, e3, e2]
    simp only [inner_three, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at *
    linear_combination 20 / 27 * ya - 28 / 27 * ab + 5 / 9 * aa
  have sq1 : ∀ {x y : E 3}, dist x y = 1 → dist x y ^ 2 = 1 := fun h => by rw [h]; norm_num
  have ra := inner_half hrx (hx 0) r0; have rv := inner_half hrx (hx 4) r4
  have ss : ⟪s - x, y - x⟫ = dist s x ^ 2 / 2 := by rw [inner_of rfl (sq1 hyx) (sq1 hsy)]; ring
  have sa : ⟪s - x, u 0 - x⟫ = dist s x ^ 2 / 2 := by rw [inner_of rfl (sq1 (hx 0)) (sq1 s0)]; ring
  have sv : ⟪s - x, u 4 - x⟫ = dist s x ^ 2 / 2 := by rw [inner_of rfl (sq1 (hx 4)) (sq1 s4)]; ring
  have sr : ⟪r - x, s - x⟫ = dist s x ^ 2 / 2 := by rw [inner_of (sq1 hrx) rfl (sq1 hrs)]; ring
  have ry : ⟪r - x, y - x⟫ < 1 / 2 := by
    rw [inner_of (sq1 hrx) (sq1 hyx) rfl]
    have := one_lt_pow₀ hry (n := 2) (by decide); linarith
  have ya' : ⟪y - x, u 0 - x⟫ = 1 / 2 := by rw [real_inner_comm]; exact ya
  have D1 := det_mul (y-x) (u 0 - x) (u 4 - x) (u 4 - x)
  have D2 := det_mul (y-x) (u 0 - x) (r - x) (u 4 - x)
  have D3 := det_mul (y-x) (u 0 - x) (s - x) (u 4 - x)
  have D4 := det_mul (y-x) (u 0 - x) (r - x) (s - x)
  rw [yy, aa, ya', vv, yv, va] at D1
  rw [yy, aa, ya', rv, yv, va, ra] at D2
  rw [yy, aa, ya', sv, yv, va, ss, sa] at D3
  rw [yy, aa, ya', sr, ss, sa, ra] at D4
  have hs : 1 ≤ dist s x ^ 2 := one_le_pow₀ hsx
  generalize dist s x ^ 2 = m at *
  generalize ⟪r - x, y - x⟫ = t at *
  generalize det (y-x) (u 0 - x) (u 4 - x) = V at *
  generalize det (y-x) (u 0 - x) (r - x) = R at *
  generalize det (y-x) (u 0 - x) (s - x) = S at *
  have key : (V * V) * (R * S) = (R * V) * (S * V) := by ring
  rw [D1, D2, D3, D4] at key
  have : m * (1 - t) = 0 := by linear_combination (729 * 27 / (27 * 66)) * key
  rcases mul_eq_zero.1 this with h | h <;> linarith

/-- Four points of a circle are affinely dependent. -/
theorem circle_four {u : Fin 4 → E 3} (hxy : x ≠ y) (hx : ∀ i, dist (u i) x = 1)
    (hy : ∀ i, dist (u i) y = 1) : ∃ c : Fin 4 → ℝ, c ≠ 0 ∧ ∑ i, c i = 0 ∧
      ∀ z : E 3, ∑ i, c i * (dist z (u i) ^ 2 - 1) = 0 := by
  let v : Fin 4 → E 3 := ![u 1 - u 0, u 2 - u 0, u 3 - u 0, y - x]
  have orth : ∀ i j, ⟪u i - u j, y - x⟫ = 0 := by
    intro i j
    have h1 := inner_of (o := x) (x := u i) (y := y) rfl rfl rfl
    have h2 := inner_of (o := x) (x := u j) (y := y) rfl rfl rfl
    rw [hx, hy] at h1 h2
    rw [← sub_sub_sub_cancel_right (u i) (u j) x, inner_sub_left, h1, h2, sub_self]
  have dep : ¬ LinearIndependent ℝ v := fun h => by
    have := h.fintype_card_le_finrank
    simp at this
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 dep
  have hg' : g 0 • (u 1 - u 0) + g 1 • (u 2 - u 0) + g 2 • (u 3 - u 0) + g 3 • (y - x) = 0 := by
    rw [← hg, Fin.sum_univ_four]; rfl
  have g3 : g 3 = 0 := by
    have := congrArg (fun w => ⟪w, y - x⟫) hg'
    simp only [inner_add_left, real_inner_smul_left, orth, mul_zero, zero_add, inner_zero_left] at this
    exact (mul_eq_zero.1 this).resolve_right (real_inner_self_pos.2 (sub_ne_zero.2 hxy.symm)).ne'
  rw [g3, zero_smul, add_zero] at hg'
  refine ⟨![-(g 0 + g 1 + g 2), g 0, g 1, g 2], ?_, ?_, fun z => ?_⟩
  · intro h
    have h1 := congrFun h 1; have h2 := congrFun h 2; have h3 := congrFun h 3
    simp at h1 h2 h3
    fin_cases i <;> simp_all
  · simp [Fin.sum_univ_four]; ring
  · have ex : ∀ i, dist z (u i) ^ 2 - 1 = ⟪z - x, z - x⟫ - 2 * ⟪u i - x, z - x⟫ := by
      intro i
      have := inner_of (o := x) (x := u i) (y := z) rfl rfl rfl
      rw [hx, dist_comm (u i) z] at this
      have hz : ⟪z - x, z - x⟫ = dist z x ^ 2 := by
        rw [real_inner_self_eq_norm_sq, dist_eq_norm]
      rw [hz, this]; ring
    have l := congrArg (fun w => ⟪w, z - x⟫) hg'
    simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at l
    have d : ∀ i, ⟪u i - u 0, z - x⟫ = ⟪u i - x, z - x⟫ - ⟪u 0 - x, z - x⟫ := fun i => by
      rw [← inner_sub_left, sub_sub_sub_cancel_right]
    rw [d, d, d] at l
    simp only [ex, Fin.sum_univ_four]
    simp
    linear_combination -2 * l

end ContactProofs.Enum
