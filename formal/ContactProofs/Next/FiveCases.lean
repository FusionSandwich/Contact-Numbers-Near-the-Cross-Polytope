/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Next.FrameFive

/-! # NEXT §3. Four obstructions in five dimensions -/

noncomputable section
namespace ContactProofs.Next.Five

variable {a m b c d e x y z t : Site}

/-- Opposite poles give identical sums of excesses at every site. -/
theorem opposite (am : W a m = 1) (ba : W b a = 0) (bm : W b m = 0)
    (ca : W c a = 0) (cm : W c m = 0) (bc : W b c = 1)
    (x : Site) (h : W x c = 0) : W x b = S a m x := by
  let o := (1/2 : ℝ) • (a+m)
  have hb : dist b o ^ 2 = 1/2 := by
    have r := centred am b
    rw [S,ba,bm] at r
    unfold o
    linarith
  have hc : dist c o ^ 2 = 1/2 := by
    have r := centred am c
    rw [S,ca,cm] at r
    unfold o
    linarith
  have ho := (diameter_bound hb hc).2 (show dist b c ^ 2 = 2 by unfold W at bc; linarith)
  have he := centred bc x
  rw [S,h,add_zero,← ho] at he
  exact he.trans (centred am x).symm

set_option maxHeartbeats 900000 in
/-- Petersen core. The vertex z fixes the angle between the two apices.
All coordinates in this calculation are twice the physical inner products
with the corresponding axes, scaled by another factor two. -/
theorem petersen (h : Frame a m b c d e) (w : 0 < W d e)
    (za : W z a = 0) (zm : W z m = 1) (zb : W z b = 0) (zc : W z c = 1)
    (zd : W z d = 0) (ze : W z e = 0)
    (xa : W x a = 0) (xm : W x m = 0) (xb : W x b = 0) (xc : W x c = 0)
    (xd : W x d = 0) (xe : 0 < W x e)
    (ya : W y a = 0) (ym : 0 < W y m) (yb : W y b = 0) (yc : W y c = 0)
    (yd : 0 ≤ W y d) (ye : 0 ≤ W y e) (zy : W z y = 0) (xy : W x y = 0) : False := by
  have sz : S a m z = 1 := by simp [S,za,zm]
  have sx : S a m x = 0 := by simp [S,xa,xm]
  have sy : 0 < S a m y := by simpa [S,ya] using ym
  have nw : W d e ≠ 1 := by
    intro he
    linarith only [h.diameter he z,sz,zd,ze]
  have det : 1 - W d e ^ 2 ≠ 0 := by
    intro he
    have hf : (W d e + 1)*(W d e - 1) = 0 := by linarith
    exact nw (sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left (by linarith)))
  have zz := h.gram det z z
  simp only [C,diag,sz,za,zb,zc,zd,ze] at zz
  have ew : W d e = 3/5 := by
    apply mul_left_cancel₀ (show W d e + 1 ≠ 0 by linarith)
    linear_combination - (1/5) * zz
  have yz := h.gram det z y
  have yx := h.gram det y x
  simp only [C,sz,za,zb,zc,zd,ze,ya,yb,yc,zy,ew] at yz
  rw [flip y x,xy] at yx
  simp only [C,sx,xa,xb,xc,xd,ya,yb,yc,ew] at yx
  have hp : 0 < S a m y - 2 * W y e + 3/5 * (S a m y - 2 * W y d) := by
    linarith only [yz,yd]
  linarith only [mul_pos hp xe,yx,sy]

/-- Two frames. Read the first three unshared poles with the sign that
touches the test site. The second opposite has last coordinate at most two. -/
theorem two_frames (h : Frame a m b c d e) (de : W d e = 0)
    (xa : 0 < W x a) (xm : W x m = 0) (xb : W x b = 0) (xc : W x c = 0)
    (xd : W x d = 0) (xe : W x e = 0)
    (ya : W y a = 1) (ym : W y m = 0) (yb : W y b = 1) (yc : W y c = 1)
    (yd : W y d = 1) (xy : W x y = 0) : False := by
  have det : 1 - W d e ^ 2 ≠ 0 := by norm_num [de]
  have yy := h.gram det y y
  have hx := h.gram det x y
  simp only [C,S,diag,de,ya,ym,yb,yc,yd] at yy
  simp only [C,S,de,xm,xb,xc,xd,xe,ya,ym,yb,yc,yd,xy] at hx
  have hp : 1 - 2 * W y e ≤ 2 := by nlinarith only [yy]
  linarith only [hx,xa,mul_le_mul_of_nonneg_left hp xa.le]

set_option maxHeartbeats 1400000 in
/-- Three pairs and a triangle. Use two outsiders and the remaining
triangle site. The positive product of the two outsiders forces both
coefficients in the last block to be positive. -/
theorem triangle (h : Frame a m b c d e) (w : 0 < W d e)
    (xa : W x a = 0) (xm : 0 < W x m) (xb : W x b = 0)
    (xc : W x c = S a m x) (xe : W x e = 0)
    (za : 0 < W z a) (zm : W z m = 0) (zb : W z b = 0)
    (zc : W z c = 0) (zd : W z d = 0) (ze : W z e = 0)
    (ta : W t a = 0) (tm : W t m = 0) (tb : W t b = 0) (tc : W t c = 0)
    (td : 0 < W t d) (te : 0 < W t e) (xz : W x z = 0) (xt : W x t = 0) : False := by
  have sx : 0 < S a m x := by simpa [S,xa] using xm
  have sz : 0 < S a m z := by simpa [S,zm] using za
  have za' : W z a = S a m z := by simp [S,zm]
  have st : S a m t = 0 := by simp [S,ta,tm]
  have hlt : W d e < 1 := by
    let o := (1/2 : ℝ) • (a+m)
    have hd : dist d o ^ 2 = 1/2 := by
      have r := centred h.am d
      rw [S,h.da,h.dm] at r
      unfold o
      linarith
    have he : dist e o ^ 2 = 1/2 := by
      have r := centred h.am e
      rw [S,h.ea,h.em] at r
      unfold o
      linarith
    refine lt_of_le_of_ne (by unfold W; linarith [(diameter_bound hd he).1]) ?_
    intro heq
    linarith only [h.diameter heq t,st,td,te]
  have det : 0 < 1 - W d e ^ 2 := by nlinarith
  have hxz := h.gram det.ne' x z
  have hxt := h.gram det.ne' x t
  simp only [C,xa,xb,xc,xe,za',zb,zc,zd,ze,xz] at hxz
  simp only [C,xa,xb,xc,xe,st,ta,tb,tc,xt] at hxt
  have eq : (1-W d e) * (2*(S a m x + S a m z) + S a m x * S a m z) =
      (2*S a m x - 2*W x d)*S a m z := by
    apply mul_left_cancel₀ (show 1+W d e ≠ 0 by linarith)
    linear_combination hxz
  have pos : 0 < S a m x - 2*W x d + W d e * S a m x := by
    apply pos_of_mul_pos_left _ sz.le
    linarith only [eq,mul_pos (sub_pos.mpr hlt) (add_pos sx sz)]
  have pos' : 0 < S a m x + W d e * (S a m x - 2*W x d) := by
    linarith only [mul_pos w pos,mul_pos det sx]
  linarith only [hxt,mul_pos det sx,mul_pos pos td,mul_pos pos' te]

/-- A five-pole cap. -/
structure Cap (a m b c d e x : Site) : Prop where
  pos : 0 < S a m x
  first : C a m x a = S a m x ∨ C a m x a = -S a m x
  second : C a m x b = S a m x ∨ C a m x b = -S a m x
  third : C a m x c = S a m x ∨ C a m x c = -S a m x
  fourth : C a m x d = S a m x ∨ C a m x d = -S a m x
  fifth : C a m x e = S a m x ∨ C a m x e = -S a m x

private theorem cap_size (h : Frame a m b c d e) (de : W d e = 0)
    (u : Cap a m b c d e x) : 4/3 < S a m x ∧ S a m x < 2 := by
  have eq := h.gram (by norm_num [de]) x x
  have aux {s t : ℝ} (he : s = t ∨ s = -t) : s*s = t*t := by
    rcases he with rfl|rfl <;> ring
  rw [de,diag,aux u.first,aux u.second,aux u.third] at eq
  simp only [zero_mul,add_zero,aux u.fourth,aux u.fifth] at eq
  constructor
  · by_contra! hle
    nlinarith only [eq,mul_nonneg (sub_nonneg.mpr hle) u.pos.le,hle]
  · nlinarith only [eq,sq_nonneg (S a m x - 2)]

set_option maxHeartbeats 900000 in
private theorem odd_five {s p a b c d e : ℝ} (eq : s - a - b - c = d + e)
    (lo : p < s) (hi : s < 3*p)
    (ha : a = p ∨ a = -p) (hb : b = p ∨ b = -p) (hc : c = p ∨ c = -p)
    (hd : d = p ∨ d = -p) (he : e = p ∨ e = -p) : False := by
  rcases ha with rfl|rfl <;> rcases hb with h|h <;> rcases hc with g|g <;>
    rcases hd with k|k <;> rcases he with l|l <;> linarith

/-- A sign product in five coordinates is an odd integer. Bounding the
two cap parameters suffices, without any square-root arithmetic. -/
theorem caps (h : Frame a m b c d e) (de : W d e = 0)
    (u : Cap a m b c d e x) (v : Cap a m b c d e y) (xy : W x y = 0) : False := by
  obtain ⟨hx,hx'⟩ := cap_size h de u
  obtain ⟨hy,hy'⟩ := cap_size h de v
  have eq := h.gram (by norm_num [de]) x y
  rw [de,xy] at eq
  have aux {s t p q : ℝ} (hs : s = p ∨ s = -p) (ht : t = q ∨ t = -q) :
      s*t = p*q ∨ s*t = -(p*q) := by
    rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> simp
  have hi : 2*(S a m x + S a m y) < 3*(S a m x * S a m y) := by
    linarith only [mul_lt_mul_of_pos_right hx v.pos,mul_lt_mul_of_pos_right hy u.pos]
  have lo : S a m x * S a m y < 2*(S a m x + S a m y) := by
    linarith only [mul_lt_mul_of_pos_right hx' v.pos,u.pos]
  simp only [zero_mul,add_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,one_mul,mul_zero] at eq
  exact odd_five eq lo hi (aux u.first v.first) (aux u.second v.second)
    (aux u.third v.third) (aux u.fourth v.fourth) (aux u.fifth v.fifth)
end ContactProofs.Next.Five
