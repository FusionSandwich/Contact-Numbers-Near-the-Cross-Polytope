/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.AffineTest

/-! # Rows whose largest squared weights have sum at most one

The only facts used about such a row are a lower bound for the sum and an upper bound for the sum
of the squares in terms of three numbers. -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

theorem top_part {α : Type*} (w : α → ℝ) : ∀ (p : ℕ) (A : Finset α), (∀ a ∈ A, 0 ≤ w a) → p ≤ A.card →
    ∃ B ⊆ A, B.card = p ∧ ∀ b ∈ B, ∀ a ∈ A \ B, w a ≤ w b
  | 0, A, _, _ => ⟨∅,empty_subset _,rfl,by simp⟩
  | p+1, A, h0, hp => by
    obtain ⟨a,ha,hmax⟩ := exists_max_image A w (card_pos.mp (by omega))
    obtain ⟨B,hB,hc,h⟩ := top_part w p (A.erase a) (fun b hb => h0 b (mem_of_mem_erase hb))
      (by rw [card_erase_of_mem ha]; omega)
    have hn : a ∉ B := fun hh => (mem_erase.mp (hB hh)).1 rfl
    refine ⟨insert a B,insert_subset ha (hB.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem hn,hc],fun b hb c hc => ?_⟩
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hc
    rw [mem_insert,not_or] at h2
    rcases mem_insert.mp hb with rfl | hb
    · exact hmax c h1
    · exact h b hb c (mem_sdiff.mpr ⟨mem_erase.mpr ⟨h2.1,h1⟩,h2.2⟩)

/-- The shape of a row. Here `t` is the sum of the `p` largest entries, `w` the sum of their squares,
`s` the smallest of them and `y` the sum of the others. -/
theorem row_shape {α : Type*} (x : α → ℝ) (A : Finset α) (h0 : ∀ a ∈ A, 0 ≤ x a) {p k : ℕ}
    (hp : 1 ≤ p) (hA : A.card ≤ k) (hpk : p ≤ k)
    (hc : ∀ B ⊆ A, B.card ≤ p → ∑ a ∈ B, x a ^ 2 ≤ 1) :
    ∃ w s y t : ℝ, 0 ≤ s ∧ 0 ≤ y ∧ 0 ≤ t ∧ w ≤ 1 ∧ p*s^2 ≤ w ∧ p*s ≤ t ∧ w + p*(p-1)*s^2 ≤ t^2 ∧
      t^2 ≤ p*w ∧ y ≤ (k-p)*s ∧ ∑ a ∈ A, x a = t + y ∧ ∑ a ∈ A, x a ^ 2 ≤ w + s*y := by
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hkp : (p:ℝ) ≤ k := by exact_mod_cast hpk
  by_cases hs : A.card ≤ p
  · have e : (∑ a ∈ A, x a)^2 ≤ p * ∑ a ∈ A, x a^2 := by
      refine sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_right ?_ ?_)
      · exact_mod_cast hs
      · exact sum_nonneg fun _ _ => sq_nonneg _
    refine ⟨∑ a ∈ A, x a^2,0,0,∑ a ∈ A, x a,le_rfl,le_rfl,sum_nonneg h0,hc A Subset.rfl hs,?_,?_,?_,e,
      by simp,by simp,by simp⟩
    · simpa using sum_nonneg fun a _ => sq_nonneg (x a)
    · simpa using sum_nonneg h0
    · simpa using sum_sq_le_sq_sum_of_nonneg h0
  push Not at hs
  obtain ⟨B,hB,hBc,h⟩ := top_part x p A h0 hs.le
  obtain ⟨b,hb,hmin⟩ := exists_min_image B x (card_pos.mp (by omega))
  have h1 := sum_sdiff (f := x) hB
  have h2 := sum_sdiff (f := fun a => x a^2) hB
  have hb0 := h0 b (hB hb)
  have hB0 (a : α) (ha : a ∈ B) : 0 ≤ x a := h0 a (hB ha)
  have hle (a : α) (ha : a ∈ A \ B) : x a ≤ x b := h b hb a ha
  refine ⟨∑ a ∈ B, x a^2,x b,∑ a ∈ A \ B, x a,∑ a ∈ B, x a,hb0,
    sum_nonneg fun a ha => h0 a (mem_sdiff.mp ha).1,sum_nonneg hB0,hc B hB hBc.le,?_,?_,?_,?_,?_,?_,?_⟩
  · have := card_nsmul_le_sum B (fun a => x a^2) (x b^2) fun a ha => pow_le_pow_left₀ hb0 (hmin a ha) 2
    rwa [hBc,nsmul_eq_mul] at this
  · have := card_nsmul_le_sum B x (x b) hmin
    rwa [hBc,nsmul_eq_mul] at this
  · have e (a : α) (ha : a ∈ B) : x a^2 + (p-1)*x b^2 ≤ x a * ∑ c ∈ B, x c := by
      rw [← add_sum_erase B x ha,mul_add,← sq]
      have : ((p:ℝ)-1)*x b^2 ≤ x a * ∑ c ∈ B.erase a, x c := by
        rw [mul_sum]
        have := card_nsmul_le_sum (B.erase a) (fun c => x a * x c) (x b^2) fun c hc => by
          rw [sq]
          exact mul_le_mul (hmin a ha) (hmin c (mem_of_mem_erase hc)) hb0 (hB0 a ha)
        rwa [card_erase_of_mem ha,hBc,nsmul_eq_mul,Nat.cast_sub hp,Nat.cast_one] at this
      linarith
    have := sum_le_sum e
    rw [sum_add_distrib,sum_const,hBc,nsmul_eq_mul,← sum_mul,← sq] at this
    linarith
  · have := sq_sum_le_card_mul_sum_sq (s := B) (f := x)
    rwa [hBc] at this
  · have := sum_le_card_nsmul (A \ B) x (x b) hle
    rw [card_sdiff_of_subset hB,hBc,nsmul_eq_mul,Nat.cast_sub hs.le] at this
    refine this.trans (mul_le_mul_of_nonneg_right ?_ hb0)
    have : (A.card:ℝ) ≤ k := by exact_mod_cast hA
    linarith
  · linarith
  · have : ∑ a ∈ A \ B, x a^2 ≤ x b * ∑ a ∈ A \ B, x a := by
      rw [mul_sum]
      refine sum_le_sum fun a ha => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hle a ha) (h0 a (mem_sdiff.mp ha).1)
    linarith

/-- It is enough to treat rows with `w = 1`. -/
theorem row_reduce {q w s y t c ρ o : ℝ} (hq : 0 ≤ q) (hy : 0 ≤ y) (hy3 : y ≤ 3) (ht : 0 ≤ t) (hw : w ≤ 1)
    (h7 : w+q*s^2 ≤ t^2) (hρ : 0 ≤ ρ) (ho : 0 ≤ o) (hs : ρ+7*o ≤ 1)
    (h : ∀ u : ℝ, 1 ≤ u → u^2 = 1+q*s^2 → 1+s*y ≤ c+ρ*(u+y)+o*(u+y)^2) :
    w+s*y ≤ c+ρ*(t+y)+o*(t+y)^2 := by
  let u := Real.sqrt (1+q*s^2)
  have hu : u^2 = 1+q*s^2 := Real.sq_sqrt (by positivity)
  have hu1 : 1 ≤ u := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hq (sq_nonneg s)])
  have h1 := h u hu1 hu
  by_cases hut : u ≤ t
  · have : (u+y)^2 ≤ (t+y)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith [mul_le_mul_of_nonneg_left this ho,mul_nonneg hρ (sub_nonneg.mpr hut)]
  push Not at hut
  have h2 : (u-t)*(u+t) ≤ 1-w := by nlinarith
  have h3 : u-t ≤ 1-w := by nlinarith
  have h4 : (u+y)^2-(t+y)^2 ≤ 7*(1-w) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h3 hρ,mul_le_mul_of_nonneg_left h4 ho,
    mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hw)]

/-- One interval for `s`. -/
theorem row_piece {q m s y u c ρ o a b s0 s1 R : ℝ} (hy : 0 ≤ y) (hym : y ≤ m*s) (hu : u^2 = 1+q*s^2)
    (ha : a ≤ u) (hb : u ≤ b) (hab : 0 < a+b) (h0 : s0 ≤ s) (h1 : s ≤ s1) (ho : 0 ≤ o) (hσ : 0 ≤ ρ+2*o*R)
    (hm : 0 ≤ m)
        (e0 : ∀ x ∈ Set.Icc s0 s1, (a+b)*(1 - c + o*R^2) ≤ (ρ+2*o*R)*(1+q*x^2+a*b))
    (e1 : ∀ x ∈ Set.Icc s0 s1, (a+b)*(1+m*x^2-c+o*R^2 - (ρ+2*o*R)*(m*x)) ≤ (ρ+2*o*R)*(1+q*x^2+a*b)) :
    1+s*y ≤ c+ρ*(u+y)+o*(u+y)^2 := by
  have k1 : o*(2*R*(u+y)-R^2) ≤ o*(u+y)^2 := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (u+y-R)]) ho
  have k2 : 1+q*s^2+a*b ≤ (a+b)*u := by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  have k3 := mul_le_mul_of_nonneg_left k2 hσ
  have f0 := e0 s ⟨h0,h1⟩
  have f1 := e1 s ⟨h0,h1⟩
  refine le_of_mul_le_mul_left ?_ hab
  suffices h : (a+b)*(1+s*y-c+o*R^2-(ρ+2*o*R)*y) ≤ (ρ+2*o*R)*((a+b)*u) by nlinarith
  refine le_trans ?_ k3
  by_cases hs : s ≤ ρ+2*o*R
  · have : (a+b)*((ρ+2*o*R-s)*y) ≥ 0 := mul_nonneg hab.le (mul_nonneg (sub_nonneg.mpr hs) hy)
    linarith
  · push Not at hs
    have : (a+b)*((s-(ρ+2*o*R))*(m*s-y)) ≥ 0 :=
      mul_nonneg hab.le (mul_nonneg (sub_nonneg.mpr hs.le) (sub_nonneg.mpr hym))
    linarith

end ContactProofs.PaperA
