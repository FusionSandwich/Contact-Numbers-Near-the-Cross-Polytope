/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import Mathlib

/-! # Four mutually touching additions with one free entry each: first-order motions

The equations of Theorem `th:dichotomy` in the coordinates `v = 2x/(|x|²-1)`. A nonzero solution
of the first-order equations is possible only if two free entries at one position vanish. -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA.Speeds

/-- Two sign vectors on a finite set: their scalar product and the product of all signs. -/
theorem sign_dot {κ : Type*} (S : Finset κ) (f g : κ → ℝ) (hf : ∀ k ∈ S, f k = 1 ∨ f k = -1)
    (hg : ∀ k ∈ S, g k = 1 ∨ g k = -1) :
    ∃ h : ℕ, ∑ k ∈ S, f k * g k = S.card - 2*h ∧ (∏ k ∈ S, f k) * ∏ k ∈ S, g k = (-1)^h := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp,by simp⟩
  | insert a S ha ih =>
    obtain ⟨h,h1,h2⟩ := ih (fun k hk => hf k (mem_insert_of_mem hk)) fun k hk => hg k (mem_insert_of_mem hk)
    rw [sum_insert ha, prod_insert ha, prod_insert ha, card_insert_of_notMem ha, h1]
    have h3 : f a * (∏ k ∈ S, f k) * (g a * ∏ k ∈ S, g k) = f a * g a * (-1)^h := by rw [← h2]; ring
    rw [h3]
    rcases hf a (mem_insert_self a S) with h4 | h4 <;> rcases hg a (mem_insert_self a S) with h5 | h5 <;>
      rw [h4, h5]
    · exact ⟨h,by push_cast; ring,by ring⟩
    · exact ⟨h+1,by push_cast; ring,by ring⟩
    · exact ⟨h+1,by push_cast; ring,by ring⟩
    · exact ⟨h,by push_cast; ring,by ring⟩

theorem sign_prod {κ : Type*} (S : Finset κ) (f : κ → ℝ) (hf : ∀ k ∈ S, f k = 1 ∨ f k = -1) :
    (∏ k ∈ S, f k) = 1 ∨ (∏ k ∈ S, f k) = -1 := by
  induction S using Finset.induction_on with
  | empty => exact Or.inl (by simp)
  | insert a S ha ih =>
    rw [prod_insert ha]
    rcases hf a (mem_insert_self a S) with h4 | h4 <;>
      rcases ih (fun k hk => hf k (mem_insert_of_mem hk)) with h5 | h5 <;> rw [h4, h5] <;> norm_num

/-- `√(d+c²) - c` lies within one of `√(d+1)`. -/
theorem window {D R c r : ℝ} (hr : 1 < r) (hr2 : r^2 = D+1) (hR : 0 < R) (hR2 : R^2 = D + c^2)
    (h1 : -1 < c) (h2 : c < 1) : r-1 < R-c ∧ R-c < r+1 := by
  constructor
  · by_contra! h
    have h3 : 0 < r-1+c := by nlinarith
    have h4 : R^2 ≤ (r-1+c)^2 := pow_le_pow_left₀ hR.le (by linarith) 2
    nlinarith [mul_pos (sub_pos.mpr h2) (sub_pos.mpr hr)]
  · by_contra! h
    have h4 : (r+1+c)^2 ≤ R^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith [mul_pos (by linarith : 0 < 1+c) (sub_pos.mpr hr)]

theorem even_small {x : ℝ} {m : ℤ} (h : x = 2*m) (h1 : -2 < x) (h2 : x < 2) : x = 0 := by
  have h3 : (-1:ℝ) < m := by linarith
  have h4 : (m:ℝ) < 1 := by linarith
  have h5 : -1 < m := by exact_mod_cast h3
  have h6 : m < 1 := by exact_mod_cast h4
  have : m = 0 := by omega
  rw [h, this]; simp

/-- The function `√(D+c²) - c` is injective. -/
theorem radius_inj {D R R' c c' : ℝ} (hD : 0 < D) (hR : 0 < R) (hR' : 0 < R') (hR2 : R^2 = D + c^2)
    (hR2' : R'^2 = D + c'^2) (h : R - c = R' - c') : c = c' ∧ R = R' := by
  have h1 : (R-c)*(R+c) = D := by linear_combination hR2
  have h2 : (R-c)*(R'+c') = D := by rw [h]; linear_combination hR2'
  have h3 : R - c ≠ 0 := fun h0 => by rw [h0, zero_mul] at h1; exact hD.ne h1
  have h4 : R + c = R' + c' := mul_left_cancel₀ h3 (h1.trans h2.symm)
  constructor <;> linarith

variable {d : ℕ}

/-- Four additions with one free entry each that all touch one another, with a first-order
motion `β` of the free entries. -/
structure Quad (d : ℕ) where
  e : Fin 4 → Fin d
  v : Fin 4 → Fin d → ℝ
  R : Fin 4 → ℝ
  β : Fin 4 → ℝ
  sign : ∀ i k, k ≠ e i → v i k = 1 ∨ v i k = -1
  lo : ∀ i, -1 < v i (e i)
  hi : ∀ i, v i (e i) < 1
  pos : ∀ i, 0 < R i
  rad : ∀ i, R i ^ 2 = d + v i (e i) ^ 2
  touch : ∀ i j, i ≠ j → R i + R j - ∑ k, v i k * v j k = 2
  speed : ∀ i j, i ≠ j → β i * (v j (e i) - v i (e i) / R i) + β j * (v i (e j) - v j (e j) / R j) = 0

namespace Quad

variable (q : Quad d)

def b (i : Fin 4) : ℝ := q.v i (q.e i)

theorem same_eq {i j : Fin 4} (hij : i ≠ j) (he : q.e i = q.e j) :
    ∃ h : ℕ, q.R i + q.R j - q.b i * q.b j = d + 1 - 2*h := by
  obtain ⟨h,h1,_⟩ := sign_dot (univ.erase (q.e i)) (q.v i) (q.v j)
    (fun k hk => q.sign i k (ne_of_mem_erase hk)) (fun k hk => q.sign j k (he ▸ ne_of_mem_erase hk))
  refine ⟨h,?_⟩
  have h2 := q.touch i j hij
  rw [← add_sum_erase univ _ (mem_univ (q.e i)), h1, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fin] at h2
  have hd : 1 ≤ d := (q.e i).pos
  push_cast [Nat.cast_sub hd] at h2
  have h3 : q.v j (q.e i) = q.b j := by rw [he]; rfl
  rw [h3] at h2
  change _ - (q.b i * q.b j + _) = _ at h2
  linarith

/-- The common ordinary positions. -/
def rest (x y : Fin d) : Finset (Fin d) := (univ.erase x).erase y

theorem diff_eq {i j : Fin 4} (hij : i ≠ j) (he : q.e i ≠ q.e j) :
    ∃ h : ℕ, (q.R i - q.v j (q.e i) * q.b i) + (q.R j - q.v i (q.e j) * q.b j) = d - 2*h ∧
      (∏ k ∈ rest (q.e i) (q.e j), q.v i k) * ∏ k ∈ rest (q.e i) (q.e j), q.v j k = (-1)^h := by
  have hm : q.e j ∈ univ.erase (q.e i) := mem_erase.mpr ⟨he.symm,mem_univ _⟩
  obtain ⟨h,h1,h1'⟩ := sign_dot (rest (q.e i) (q.e j)) (q.v i) (q.v j)
    (fun k hk => q.sign i k (ne_of_mem_erase (mem_of_mem_erase hk)))
    (fun k hk => q.sign j k (ne_of_mem_erase hk))
  refine ⟨h,?_,h1'⟩
  have h2 := q.touch i j hij
  have hc : (rest (q.e i) (q.e j)).card = d - 1 - 1 := by
    rw [rest, card_erase_of_mem hm, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hd : 2 ≤ d := by
    have := card_pos.mpr ⟨_,hm⟩
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
    omega
  rw [← add_sum_erase univ _ (mem_univ (q.e i)), ← add_sum_erase _ _ hm] at h2
  change _ - (_ + (_ + ∑ k ∈ rest (q.e i) (q.e j), _)) = _ at h2
  rw [h1, hc] at h2
  have h3 : ((d - 1 - 1 : ℕ):ℝ) = d - 2 := by rw [Nat.sub_sub, Nat.cast_sub hd]; norm_num
  rw [h3] at h2
  change _ - (q.b i * _ + (_ * q.b j + _)) = _ at h2
  linarith

theorem big (hd : 8 ≤ d) (i : Fin 4) : 2 < q.R i := by
  have h1 := q.rad i
  have h2 := q.pos i
  have h3 : (8:ℝ) ≤ d := by exact_mod_cast hd
  nlinarith [sq_nonneg (q.v i (q.e i))]

theorem ratio (hd : 8 ≤ d) (i : Fin 4) : |q.b i / q.R i| < 1 := by
  have h1 := q.big hd i
  rw [abs_div, abs_of_pos (by linarith : 0 < q.R i), div_lt_one (by linarith)]
  exact (abs_lt.mpr ⟨q.lo i,q.hi i⟩).trans (by linarith)

theorem eps {i j : Fin 4} (he : q.e i ≠ q.e j) : q.v j (q.e i) = 1 ∨ q.v j (q.e i) = -1 := q.sign j _ he

/-- A signed value `R - ε b` and its window. -/
theorem win (hd : 8 ≤ d) (i : Fin 4) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    Real.sqrt (d+1) - 1 < q.R i - ε * q.b i ∧ q.R i - ε * q.b i < Real.sqrt (d+1) + 1 := by
  have h3 : (8:ℝ) ≤ d := by exact_mod_cast hd
  have hr : 1 < Real.sqrt (d+1) := Real.lt_sqrt_of_sq_lt (by linarith)
  have hr2 : Real.sqrt (d+1) ^ 2 = d+1 := Real.sq_sqrt (by linarith)
  have h1 := q.rad i
  have h4 := q.lo i
  have h5 := q.hi i
  rcases hε with rfl | rfl
  · exact window hr hr2 (q.pos i) (by rw [h1]; simp [b]) (by simpa [b] using h4) (by simpa [b] using h5)
  · exact window hr hr2 (q.pos i) (by rw [h1]; simp [b]) (by simp only [b]; linarith)
      (by simp only [b]; linarith)

/-- Two points at one position whose speeds have the same sign, and a point elsewhere. -/
theorem same_sign (hd : 8 ≤ d) {i j k : Fin 4} (hij : i ≠ j) (he : q.e i = q.e j) (hk : q.e i ≠ q.e k)
    (hs : 0 < q.β i * q.β j) : q.b i = 0 ∧ q.b j = 0 ∧ q.β i = q.β j := by
  have hik : i ≠ k := fun h => hk (by rw [h])
  have hjk : j ≠ k := fun h => hk (by rw [he, h])
  have hk' : q.e j ≠ q.e k := he ▸ hk
  have e1 := q.speed i k hik
  have e2 := q.speed j k hjk
  have sk : q.v k (q.e j) = q.v k (q.e i) := by rw [he]
  rw [sk] at e2
  have ri := abs_lt.mp (q.ratio hd i)
  have rj := abs_lt.mp (q.ratio hd j)
  have rk := abs_lt.mp (q.ratio hd k)
  change q.β i * (_ - q.b i / q.R i) + q.β k * (_ - q.b k / q.R k) = 0 at e1
  change q.β j * (_ - q.b j / q.R j) + q.β k * (_ - q.b k / q.R k) = 0 at e2
  -- the signs at the position of the third point agree
  have hsame : q.v i (q.e k) = q.v j (q.e k) := by
    have key : ∀ ε, (ε = 1 ∨ ε = -1) → ∀ x : ℝ, -1 < x → x < 1 → 0 < ε * (ε - x) := by
      rintro ε (rfl | rfl) x h1 h2 <;> linarith
    have p1 := key _ (q.eps hk) _ ri.1 ri.2
    have p2 := key _ (q.eps hk) _ rj.1 rj.2
    have p3 := key _ (q.eps hk.symm) _ rk.1 rk.2
    have p4 := key _ (q.eps hk'.symm) _ rk.1 rk.2
    set ε := q.v k (q.e i)
    set x := q.v i (q.e k)
    set y := q.v j (q.e k)
    by_contra hne
    have hxy : x * y = -1 := by
      have c1 : x = 1 ∨ x = -1 := q.eps hk.symm
      have c2 : y = 1 ∨ y = -1 := q.eps hk'.symm
      rcases c1 with h1 | h1 <;> rcases c2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · rw [h1, h2]; norm_num
      · rw [h1, h2]; norm_num
      · exact absurd (h1.trans h2.symm) hne
    have hε : ε * ε = 1 := by
      rcases q.eps hk with h | h <;> change ε = _ at h <;> rw [h] <;> norm_num
    -- multiply the two equations
    have h5 : (q.β i * q.β j) * ((ε * (ε - q.b i / q.R i)) * (ε * (ε - q.b j / q.R j))) =
        -(q.β k)^2 * ((x * (x - q.b k / q.R k)) * (y * (y - q.b k / q.R k))) := by
      have a1 : q.β i * (ε - q.b i / q.R i) = -(q.β k * (x - q.b k / q.R k)) := by linarith
      have a2 : q.β j * (ε - q.b j / q.R j) = -(q.β k * (y - q.b k / q.R k)) := by linarith
      calc _ = (ε*ε) * ((q.β i * (ε - q.b i / q.R i)) * (q.β j * (ε - q.b j / q.R j))) := by ring
        _ = -(x*y) * ((q.β i * (ε - q.b i / q.R i)) * (q.β j * (ε - q.b j / q.R j))) := by rw [hε, hxy]; ring
        _ = _ := by rw [a1, a2]; ring
    have h6 := mul_pos hs (mul_pos p1 p2)
    have h7 := mul_nonneg (sq_nonneg (q.β k)) (mul_pos p3 p4).le
    linarith
  -- hence the entries agree
  obtain ⟨m,h1,_⟩ := q.diff_eq hik hk
  obtain ⟨m',h2,_⟩ := q.diff_eq hjk hk'
  rw [sk, ← hsame] at h2
  have w1 := q.win hd i (q.eps hk)
  have w2 := q.win hd j (q.eps hk)
  have h3 : (q.R i - q.v k (q.e i) * q.b i) - (q.R j - q.v k (q.e i) * q.b j) = 0 :=
    even_small (m := (m':ℤ) - m) (by push_cast; linarith) (by linarith) (by linarith)
  have hd0 : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hbR : q.b i = q.b j ∧ q.R i = q.R j := by
    have hε2 : (q.v k (q.e i))^2 = 1 := by rcases q.eps hk with h | h <;> rw [h] <;> norm_num
    obtain ⟨h4,h5⟩ := radius_inj (D := d) (R := q.R i) (R' := q.R j) (c := q.v k (q.e i) * q.b i)
      (c' := q.v k (q.e i) * q.b j) hd0 (q.pos i) (q.pos j)
      (by rw [mul_pow, hε2, one_mul]; exact q.rad i) (by rw [mul_pow, hε2, one_mul]; exact q.rad j)
      (by linarith)
    refine ⟨mul_left_cancel₀ (fun h0 => ?_) h4,h5⟩
    rw [h0] at hε2; norm_num at hε2
  obtain ⟨hb,hR⟩ := hbR
  have hββ : q.β i = q.β j := by
    rw [← hsame, ← hb, ← hR] at e2
    have hne : q.v k (q.e i) - q.b i / q.R i ≠ 0 := by
      rcases q.eps hk with h | h <;> rw [h]
      · linarith
      · intro h0; linarith
    exact mul_right_cancel₀ hne (by linarith)
  have e3 := q.speed i j hij
  have s1 : q.v j (q.e i) = q.b j := by rw [he]; rfl
  have s2 : q.v i (q.e j) = q.b i := by rw [← he]; rfl
  rw [s1, s2] at e3
  change q.β i * (_ - q.b i / q.R i) + q.β j * (_ - q.b j / q.R j) = 0 at e3
  rw [← hb, ← hR, ← hββ] at e3
  have hβ0 : q.β i ≠ 0 := fun h0 => by rw [h0, zero_mul] at hs; exact lt_irrefl _ hs
  have hRb := q.big hd i
  have e4 : q.b i - q.b i / q.R i = 0 := by
    have : q.β i * (q.b i - q.b i / q.R i) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hβ0
  have e5 : q.b i * (q.R i - 1) = 0 := by
    have : q.R i ≠ 0 := by linarith
    field_simp at e4
    linarith
  have h0 : q.b i = 0 := (mul_eq_zero.mp e5).resolve_right (by linarith)
  exact ⟨h0,hb ▸ h0,hββ⟩

end Quad

#print axioms Quad.same_sign

end ContactProofs.PaperA.Speeds
