/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FourAxes
import ContactProofs.PaperA.FourPair
import ContactProofs.PaperA.FourJets
import ContactProofs.PaperA.Threshold

/-! # Motions of added points with at most two free entries -/

open Classical Finset Matrix
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ}

namespace Jet

/-- The positions where the point touches neither pole. -/
def free (J : Jet d) : Finset (Fin d) := univ.filter fun k => |J.v k| ≠ 1

/-- The poles are fixed to first order. -/
def Still (J : Jet d) : Prop := ∀ k ∉ J.free, J.a k = 0

/-- The poles are fixed to second order. -/
def Still2 (J : Jet d) : Prop := ∀ k ∉ J.free, J.c k = 0

/-- The contact equation and its derivatives. -/
def Meets (J K : Jet d) : Prop := J.R + K.R - J.v ⬝ᵥ K.v = 2
def Meets1 (J K : Jet d) : Prop := J.a ⬝ᵥ K.v + J.v ⬝ᵥ K.a = J.r + K.r
def Meets2 (J K : Jet d) : Prop := J.c ⬝ᵥ K.v + 2 * (J.a ⬝ᵥ K.a) + J.v ⬝ᵥ K.c = J.s + K.s

theorem Meets.symm {J K : Jet d} (h : J.Meets K) : K.Meets J := by
  unfold Meets at *; rw [dotProduct_comm]; linarith
theorem Meets1.symm {J K : Jet d} (h : J.Meets1 K) : K.Meets1 J := by
  unfold Meets1 at *; rw [dotProduct_comm K.a, dotProduct_comm K.v]; linarith
theorem Meets2.symm {J K : Jet d} (h : J.Meets2 K) : K.Meets2 J := by
  unfold Meets2 at *; rw [dotProduct_comm K.c, dotProduct_comm K.v, dotProduct_comm K.a]; linarith

variable {J K : Jet d}

theorem mem_free {k : Fin d} : k ∈ J.free ↔ |J.v k| ≠ 1 := by simp [free]

theorem sign {k : Fin d} (h : k ∉ J.free) : J.v k = 1 ∨ J.v k = -1 := by
  rw [mem_free, not_not] at h
  exact (abs_eq zero_le_one).mp h

theorem inside {k : Fin d} (h : k ∈ J.free) : |J.v k| < 1 :=
  lt_of_le_of_ne (J.bound k) (mem_free.mp h)

theorem pos (J : Jet d) : 0 < J.R := by linarith [J.one]

theorem dot_on {S : Finset (Fin d)} {f g : Fin d → ℝ} (h : ∀ k ∉ S, f k = 0) :
    f ⬝ᵥ g = ∑ k ∈ S, f k * g k :=
  (sum_subset (subset_univ S) fun k _ hk => by rw [h k hk, zero_mul]).symm

theorem dot_on' {S : Finset (Fin d)} {f g : Fin d → ℝ} (h : ∀ k ∉ S, g k = 0) :
    f ⬝ᵥ g = ∑ k ∈ S, f k * g k := by
  rw [dotProduct_comm, dot_on h]; exact sum_congr rfl fun k _ => mul_comm _ _

theorem r_zero (h : J.a = 0) : J.r = 0 := by
  have := J.rad1
  rw [h, dotProduct_zero] at this
  exact (mul_eq_zero.mp this).resolve_left J.pos.ne'

theorem s_zero (h : J.a = 0) (hc : J.c = 0) : J.s = 0 := by
  have := J.rad2
  rw [h, hc, r_zero h, dotProduct_zero, dotProduct_zero] at this
  exact (mul_eq_zero.mp (by linarith : J.R * J.s = 0)).resolve_left J.pos.ne'

/-- A point touching a pole on every axis is fixed. -/
theorem cap_a (h : J.free = ∅) (hs : J.Still) : J.a = 0 := by
  ext k; exact hs k (by simp [h])

theorem cap_c (h : J.free = ∅) (hs : J.Still2) : J.c = 0 := by
  ext k; exact hs k (by simp [h])

theorem line_zero {β b σ ρ R : ℝ} (hσ : |σ| = 1) (hb : |b| < 1) (hR : 1 < R) (h1 : β * σ = ρ) (h2 : R * ρ = b * β) :
    β = 0 := by
  have h3 : β * (R * σ - b) = 0 := by rw [← h1] at h2; linear_combination h2
  refine (mul_eq_zero.mp h3).resolve_right fun h4 => ?_
  have h5 : |R * σ| = |b| := by rw [show R * σ = b by linarith]
  rw [abs_mul, hσ, mul_one, abs_of_pos (by linarith)] at h5
  linarith

/-- A point with one free entry that touches a fixed point with a sign there is fixed. -/
theorem one_a {e : Fin d} (hf : J.free = {e}) (hs : J.Still) (hK : K.a = 0) (hm : J.Meets1 K)
    (he : |K.v e| = 1) : J.a = 0 := by
  have h0 : ∀ k ∉ ({e} : Finset (Fin d)), J.a k = 0 := fun k hk => hs k (hf ▸ hk)
  have h1 : J.a e * K.v e = J.r := by
    have := hm
    rw [Meets1, hK, dotProduct_zero, r_zero hK, dot_on h0, sum_singleton] at this
    linarith
  have h2 : J.R * J.r = J.v e * J.a e := by rw [J.rad1, dot_on' h0, sum_singleton]
  have h3 := line_zero he (inside (hf ▸ mem_singleton_self e)) J.one h1 h2
  ext k
  by_cases hk : k = e
  · rw [hk]; exact h3
  · exact h0 k (by simpa using hk)

theorem one_c {e : Fin d} (hf : J.free = {e}) (hs : J.Still2) (hJ : J.a = 0) (hK : K.a = 0) (hK2 : K.c = 0)
    (hm : J.Meets2 K) (he : |K.v e| = 1) : J.c = 0 := by
  have h0 : ∀ k ∉ ({e} : Finset (Fin d)), J.c k = 0 := fun k hk => hs k (hf ▸ hk)
  have h1 : J.c e * K.v e = J.s := by
    have := hm
    rw [Meets2, hK, hK2, dotProduct_zero, dotProduct_zero, s_zero hK hK2, dot_on h0, sum_singleton] at this
    linarith
  have h2 : J.R * J.s = J.v e * J.c e := by
    have := J.rad2
    rw [hJ, r_zero hJ, dotProduct_zero, dot_on' h0, sum_singleton] at this
    linarith
  have h3 := line_zero he (inside (hf ▸ mem_singleton_self e)) J.one h1 h2
  ext k
  by_cases hk : k = e
  · rw [hk]; exact h3
  · exact h0 k (by simpa using hk)

section two
variable {p q : Fin d} (hpq : p ≠ q) (hf : J.free = {p,q})
include hpq hf

theorem pair_norm : J.v p ^ 2 + J.v q ^ 2 < J.R ^ 2 := by
  rw [J.rad]
  have : ∑ k ∈ ({p,q} : Finset (Fin d)), J.v k * J.v k ≤ J.v ⬝ᵥ J.v :=
    sum_le_univ_sum_of_nonneg fun k => mul_self_nonneg _
  rw [sum_pair hpq] at this
  linarith

theorem pair_eq (hs : J.Still) (hK : K.a = 0) (hm : J.Meets1 K) : J.a p * K.v p + J.a q * K.v q = J.r := by
  have h0 : ∀ k ∉ ({p,q} : Finset (Fin d)), J.a k = 0 := fun k hk => hs k (hf ▸ hk)
  have := hm
  rw [Meets1, hK, dotProduct_zero, r_zero hK, dot_on h0, sum_pair hpq] at this
  linarith

theorem pair_rad (hs : J.Still) : J.R * J.r = J.v p * J.a p + J.v q * J.a q := by
  have h0 : ∀ k ∉ ({p,q} : Finset (Fin d)), J.a k = 0 := fun k hk => hs k (hf ▸ hk)
  rw [J.rad1, dot_on' h0, sum_pair hpq]

theorem pair_zero (hs : J.Still) (hp : J.a p = 0) (hq : J.a q = 0) : J.a = 0 := by
  ext k
  by_cases hk : k ∈ J.free
  · rw [hf, mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl <;> assumption
  · exact hs k hk

/-- Two free entries and two fixed neighbours with different signs there: no second-order motion. -/
theorem two_a {K' : Jet d} (hs : J.Still) (hs2 : J.Still2) (hK : K.a = 0) (hK2 : K.c = 0)
    (hK' : K'.a = 0) (hK2' : K'.c = 0) (h1 : J.Meets1 K) (h2 : J.Meets2 K) (h1' : J.Meets1 K') (h2' : J.Meets2 K')
    (hne : K.v p ≠ K'.v p ∨ K.v q ≠ K'.v q) : J.a = 0 := by
  have h0 : ∀ k ∉ ({p,q} : Finset (Fin d)), J.a k = 0 := fun k hk => hs k (hf ▸ hk)
  have h0' : ∀ k ∉ ({p,q} : Finset (Fin d)), J.c k = 0 := fun k hk => hs2 k (hf ▸ hk)
  have e1 := pair_eq hpq hf hs hK h1
  have e2 := pair_eq hpq hf hs hK' h1'
  have e3 : J.c p * K.v p + J.c q * K.v q = J.s := by
    have := h2
    rw [Meets2, hK, hK2, dotProduct_zero, dotProduct_zero, s_zero hK hK2, dot_on h0', sum_pair hpq] at this
    linarith
  have e4 : J.c p * K'.v p + J.c q * K'.v q = J.s := by
    have := h2'
    rw [Meets2, hK', hK2', dotProduct_zero, dotProduct_zero, s_zero hK' hK2', dot_on h0', sum_pair hpq] at this
    linarith
  have e5 := pair_rad hpq hf hs
  have e6 : J.R * J.s + J.r^2 = J.v p * J.c p + J.v q * J.c q + J.a p ^ 2 + J.a q ^ 2 := by
    rw [J.rad2, dot_on' h0', dot_on h0, sum_pair hpq, sum_pair hpq]; ring
  have e7 := pair_norm hpq hf
  set β := J.a p
  set γ := J.a q
  set β2 := J.c p
  set γ2 := J.c q
  set b := J.v p
  set c := J.v q
  have hdet : β2 * γ = β * γ2 := by
    rcases hne with h | h
    · refine mul_left_cancel₀ (sub_ne_zero.mpr h) ?_
      linear_combination γ * (e3 - e4) - γ2 * (e1 - e2)
    · refine mul_left_cancel₀ (sub_ne_zero.mpr h) ?_
      linear_combination β2 * (e1 - e2) - β * (e3 - e4)
  have hβ : (J.r^2 - β^2 - γ^2) * β = 0 := by
    linear_combination β * e6 + J.R * β * e3 - J.R * β2 * e1 + J.R * K.v q * hdet - β2 * e5 - c * hdet
  have hγ : (J.r^2 - β^2 - γ^2) * γ = 0 := by
    linear_combination γ * e6 + J.R * γ * e3 - J.R * γ2 * e1 - J.R * K.v p * hdet - γ2 * e5 + b * hdet
  by_cases h3 : J.r^2 - β^2 - γ^2 = 0
  · have h4 : J.R^2 * (β^2 + γ^2) ≤ (b^2 + c^2) * (β^2+γ^2) := by
      have : J.R^2 * (β^2+γ^2) = (b*β + c*γ)^2 := by rw [← e5]; linear_combination -J.R^2 * h3
      rw [this]
      nlinarith [sq_nonneg (b*γ - c*β)]
    have h5 : β^2 + γ^2 ≤ 0 := by
      by_contra! h6
      have := mul_lt_mul_of_pos_right e7 h6
      linarith
    exact pair_zero hpq hf hs (pow_eq_zero_iff two_ne_zero |>.mp (by nlinarith [sq_nonneg β, sq_nonneg γ]))
      (pow_eq_zero_iff two_ne_zero |>.mp (by nlinarith [sq_nonneg β, sq_nonneg γ]))
  · exact pair_zero hpq hf hs ((mul_eq_zero.mp hβ).resolve_left h3) ((mul_eq_zero.mp hγ).resolve_left h3)

end two

/-! ### Integrality -/

/-- The scalar product of the signs on a set. -/
theorem dot_split {S : Finset (Fin d)} (hJ : J.free ⊆ S) (hK : K.free ⊆ S) :
    ∃ n : ℕ, J.v ⬝ᵥ K.v = ∑ k ∈ S, J.v k * K.v k + (d - S.card - 2*n) := by
  obtain ⟨n,h1,_⟩ := Speeds.sign_dot (univ \ S) J.v K.v
    (fun k hk => sign fun h => (mem_sdiff.mp hk).2 (hJ h)) (fun k hk => sign fun h => (mem_sdiff.mp hk).2 (hK h))
  refine ⟨n,?_⟩
  rw [dotProduct, ← sum_sdiff (subset_univ S), h1, card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin,
    Nat.cast_sub (by simpa using card_le_univ S)]
  ring

theorem radius (J : Jet d) : J.R^2 = 1 + ∑ k ∈ J.free, J.v k ^ 2 + (d - J.free.card) := by
  have : ∑ k ∈ univ \ J.free, J.v k * J.v k = (univ \ J.free).card := by
    rw [card_eq_sum_ones, Nat.cast_sum]
    refine sum_congr rfl fun k hk => ?_
    rcases sign (mem_sdiff.mp hk).2 with h | h <;> rw [h] <;> norm_num
  rw [J.rad, dotProduct, ← sum_sdiff (subset_univ J.free), this, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
    Nat.cast_sub (by simpa using card_le_univ J.free)]
  simp only [← sq]
  ring

end Jet

#print axioms Jet.two_a
#print axioms Jet.radius

end ContactProofs.PaperA
