/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.Five3

/-! # The last graphs with eight, nine and ten labels are dead -/

open Finset Classical
namespace ContactProofs.Enum
open Next

theorem touches {d n G : ℕ} {p : Fin n → E d} (hl : Layout p) (hs : Shows (row G) p)
    (i j : Fin n) (h : (row G i).testBit j = false) : dist (p i) (p j) = 1 := touch_of hl hs h

theorem apart {d n G : ℕ} {p : Fin n → E d} (hs : Shows (row G) p) (i j : Fin n) (hij : i ≠ j)
    (h : (row G i).testBit j = true) : 1 < dist (p i) (p j) := ((hs i j).1 h).resolve_left hij

theorem dead_8 : Dead 3 8 (row 0x9c006c007400b800d800e400020001) := by
  intro p hl hs
  have t := touches hl hs
  exact six_ring (x := p 0) (y := p 1) (u := fun i => p ((![2,3,5,7,6,4] : Fin 6 → Fin 8) i))
    (hl.inj.comp (by decide)) (t _ _ (by decide +kernel))
    (fun i => t _ _ (by revert i; decide +kernel)) (fun i => t _ _ (by revert i; decide +kernel))
    (fun i => t _ _ (by revert i; decide +kernel)) (hl.sep _ _ (by decide))

theorem dead_9a : Dead 3 9 (row 0x17100f201cc01b401b8005c006c00820101) := by
  intro p hl hs
  have t := touches hl hs
  exact path_square (x := p 0) (y := p 1) (r := p 7) (s := p 8)
    (u := fun i => p ((![2,4,6,5,3] : Fin 5 → Fin 9) i))
    (hl.inj.comp (by decide)) (t _ _ (by decide +kernel))
    (fun i => t _ _ (by revert i; decide +kernel)) (fun i => t _ _ (by revert i; decide +kernel))
    (fun i => t _ _ (by revert i; decide +kernel)) (t _ _ (by decide +kernel))
    (apart hs _ _ (by decide) (by decide +kernel)) (hl.sep _ _ (by decide))
    (t _ _ (by decide +kernel)) (t _ _ (by decide +kernel)) (t _ _ (by decide +kernel))
    (t _ _ (by decide +kernel)) (t _ _ (by decide +kernel)) (t _ _ (by decide +kernel))

theorem dead_9b : Dead 3 9 (row 0x10f00f100f200f400f80118012401420181) := by
  intro p hl hs
  have t := touches hl hs
  exact four_caps (z := p 8) (p := fun i => p ((![0,1,2,3] : Fin 4 → Fin 9) i))
    (q := fun i => p ((![7,6,5,4] : Fin 4 → Fin 9) i))
    (fun i j => by revert i j; exact fun i j h => t _ _ (by revert i j; decide +kernel))
    (fun i j => by revert i j; exact fun i j h => t _ _ (by revert i j; decide +kernel))
    (fun i => hl.inj.ne (by revert i; decide)) (fun i => t _ _ (by revert i; decide +kernel))

theorem dead_9c : Dead 3 9 (row 0x13c00dc00ec017401b801d801e400020001) := by
  intro p hl hs
  have t := touches hl hs
  exact six_ring (x := p 0) (y := p 1) (u := fun i => p ((![2,3,5,7,8,6] : Fin 6 → Fin 9) i))
    (hl.inj.comp (by decide)) (t _ _ (by decide +kernel))
    (fun i => t _ _ (by revert i; decide +kernel)) (fun i => t _ _ (by revert i; decide +kernel))
    (fun i => t _ _ (by revert i; decide +kernel)) (hl.sep _ _ (by decide))

theorem dead_10 : Dead 3 10 (row 0x325031900ce00f202740178019c02ac00c30303) := by
  intro p hl hs
  have t := touches hl hs
  obtain ⟨c, hc, h0, h⟩ := circle_four (x := p 0) (y := p 1)
    (u := fun i => p ((![2,3,4,5] : Fin 4 → Fin 10) i)) (hl.inj.ne (by decide))
    (fun i => t _ _ (by revert i; decide +kernel)) (fun i => t _ _ (by revert i; decide +kernel))
  simp only [Fin.sum_univ_four] at h0 h
  have z : ∀ i j : Fin 10, (row 0x325031900ce00f202740178019c02ac00c30303 i).testBit j = false →
      dist (p i) (p j) ^ 2 - 1 = 0 := fun i j e => by rw [t i j e]; norm_num
  have f : ∀ i j : Fin 10, i ≠ j → (row 0x325031900ce00f202740178019c02ac00c30303 i).testBit j = true →
      0 < dist (p i) (p j) ^ 2 - 1 := fun i j hij e => by
    have := one_lt_pow₀ (apart hs i j hij e) (n := 2) (by decide); linarith
  have h6 := h (p 6); have h7 := h (p 7); have h8 := h (p 8); have h9 := h (p 9)
  have h2 := h (p 2)
  change c 0 * (dist (p 6) (p 2) ^ 2 - 1) + c 1 * (dist (p 6) (p 3) ^ 2 - 1) +
    c 2 * (dist (p 6) (p 4) ^ 2 - 1) + c 3 * (dist (p 6) (p 5) ^ 2 - 1) = 0 at h6
  change c 0 * (dist (p 7) (p 2) ^ 2 - 1) + c 1 * (dist (p 7) (p 3) ^ 2 - 1) +
    c 2 * (dist (p 7) (p 4) ^ 2 - 1) + c 3 * (dist (p 7) (p 5) ^ 2 - 1) = 0 at h7
  change c 0 * (dist (p 8) (p 2) ^ 2 - 1) + c 1 * (dist (p 8) (p 3) ^ 2 - 1) +
    c 2 * (dist (p 8) (p 4) ^ 2 - 1) + c 3 * (dist (p 8) (p 5) ^ 2 - 1) = 0 at h8
  change c 0 * (dist (p 9) (p 2) ^ 2 - 1) + c 1 * (dist (p 9) (p 3) ^ 2 - 1) +
    c 2 * (dist (p 9) (p 4) ^ 2 - 1) + c 3 * (dist (p 9) (p 5) ^ 2 - 1) = 0 at h9
  change c 0 * (dist (p 2) (p 2) ^ 2 - 1) + c 1 * (dist (p 2) (p 3) ^ 2 - 1) +
    c 2 * (dist (p 2) (p 4) ^ 2 - 1) + c 3 * (dist (p 2) (p 5) ^ 2 - 1) = 0 at h2
  rw [z 6 2 (by decide +kernel), z 6 3 (by decide +kernel)] at h6
  rw [z 7 4 (by decide +kernel), z 7 5 (by decide +kernel)] at h7
  rw [z 8 2 (by decide +kernel), z 8 5 (by decide +kernel)] at h8
  rw [z 9 3 (by decide +kernel), z 9 4 (by decide +kernel)] at h9
  rw [z 2 4 (by decide +kernel), dist_self] at h2
  have a1 := f 6 4 (by decide) (by decide +kernel); have a2 := f 6 5 (by decide) (by decide +kernel)
  have b1 := f 7 2 (by decide) (by decide +kernel); have b2 := f 7 3 (by decide) (by decide +kernel)
  have c1 := f 8 3 (by decide) (by decide +kernel); have c2 := f 8 4 (by decide) (by decide +kernel)
  have d1 := f 9 2 (by decide) (by decide +kernel); have d2 := f 9 5 (by decide) (by decide +kernel)
  have e1 := f 2 3 (by decide) (by decide +kernel); have e2 := f 2 5 (by decide) (by decide +kernel)
  have opp : ∀ {r s a b : ℝ}, 0 < a → 0 < b → r * a + s * b = 0 → (0 < r → s < 0) ∧ (r = 0 → s = 0) ∧
      (r < 0 → 0 < s) := by
    intro r s a b ha hb h
    refine ⟨fun hr => ?_, fun hr => ?_, fun hr => ?_⟩
    · by_contra hs; push Not at hs
      nlinarith [mul_pos hr ha, mul_nonneg hs hb.le]
    · subst hr
      have : s * b = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right hb.ne'
    · by_contra hs; push Not at hs
      nlinarith [mul_neg_of_neg_of_pos hr ha, mul_nonpos_of_nonpos_of_nonneg hs hb.le]
  -- signs of `c 0, c 1`; of `c 1, c 2`; of `c 0, c 3`
  have o1 := opp b1 b2 (by linarith : c 0 * _ + c 1 * _ = 0)
  have o2 := opp c1 c2 (by linarith : c 1 * _ + c 2 * _ = 0)
  have o3 := opp d1 d2 (by linarith : c 0 * _ + c 3 * _ = 0)
  rcases lt_trichotomy (c 0) 0 with h' | h' | h'
  · have p1 := o1.2.2 h'; have p3 := o3.2.2 h'
    nlinarith [mul_pos p1 e1, mul_pos p3 e2]
  · refine hc (funext fun i => ?_)
    have p1 := o1.2.1 h'; have p3 := o3.2.1 h'; have p2 := o2.2.1 p1
    fin_cases i <;> simp [h', p1, p2, p3]
  · have p1 := o1.1 h'; have p3 := o3.1 h'
    nlinarith [mul_neg_of_neg_of_pos p1 e1, mul_neg_of_neg_of_pos p3 e2]

end ContactProofs.Enum
