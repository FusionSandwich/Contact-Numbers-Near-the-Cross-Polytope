/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FourCases
import ContactProofs.Statements

/-! # First-order motions when a cap occurs -/

open Classical Finset Matrix
noncomputable section
namespace ContactProofs.PaperA.Jet

variable {d : ℕ} {J H Z : Jet d}

theorem cap_radius (hZ : Z.free = ∅) : Z.R^2 = d + 1 := by
  rw [Z.radius, hZ]; simp; ring

theorem cap_base (hd : 8 ≤ d) (ho : ¬ Values.OddSquare d) (hZ : Z.free = ∅) : Pair.Base d Z.R := by
  refine ⟨hd,Z.pos,cap_radius hZ,fun n hn => ?_⟩
  by_contra hodd
  rw [Int.not_even_iff_odd] at hodd
  obtain ⟨m,rfl⟩ := hodd
  have h1 := cap_radius hZ
  rw [← hn] at h1
  have h2 : (2*m+1)^2 = (d:ℤ)+1 := by exact_mod_cast h1
  have h3 : (0:ℤ) < 2*m+1 := by exact_mod_cast hn ▸ Z.pos
  obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m)
  have h4 : d = 4*k*(k+1) := by zify; linarith
  refine ho ⟨k,?_,h4⟩
  by_contra! h
  have : k = 0 := by omega
  rw [this] at h4
  omega

theorem mul_sign {x y : ℝ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) : x * y = 1 ∨ x * y = -1 := by
  rcases hx with h | h <;> rcases hy with h' | h' <;> rw [h, h'] <;> norm_num

set_option maxHeartbeats 1000000 in
theorem two_first' (hd : 8 ≤ d) (ho : ¬ Values.OddSquare d) {e p q : Fin d} (hpq : p ≠ q) (heq : e ≠ q)
    (hZ : Z.free = ∅) (hH : H.free = {e}) (hJ : J.free = {p,q}) (hZa : Z.a = 0) (hHa : H.a = 0)
    (hs : J.Still) (mJZ : J.Meets Z) (mJH : J.Meets H) (mHZ : H.Meets Z) (nJZ : J.Meets1 Z) (nJH : J.Meets1 H) :
    J.a = 0 := by
  have hB := cap_base hd ho hZ
  have hr2 := cap_radius hZ
  have hdr : (8:ℝ) ≤ d := by exact_mod_cast hd
  set r := Z.R
  have hr1 : 1 < r := Z.one
  have z2 : ∀ k, Z.v k * Z.v k = 1 := fun k => by
    rcases sign (J := Z) (k := k) (by simp [hZ]) with h | h <;> rw [h] <;> norm_num
  have zs : ∀ k, Z.v k = 1 ∨ Z.v k = -1 := fun k => sign (by simp [hZ])
  have zabs : ∀ k, |Z.v k| = 1 := fun k => by rcases zs k with h | h <;> rw [h] <;> norm_num
  -- the entries relative to the cap
  set v := H.v e * Z.v e with hvd
  set b := J.v p * Z.v p with hbd
  set c := J.v q * Z.v q with hcd
  have hv : |v| < 1 := by rw [hvd, abs_mul, zabs, mul_one]; exact inside (by simp [hH])
  have hb : |b| < 1 := by rw [hbd, abs_mul, zabs, mul_one]; exact inside (by simp [hJ])
  have hc : |c| < 1 := by rw [hcd, abs_mul, zabs, mul_one]; exact inside (by simp [hJ])
  have hv2 : v^2 = H.v e ^ 2 := by rw [hvd]; linear_combination H.v e ^ 2 * z2 e
  have hb2 : b^2 = J.v p ^ 2 := by rw [hbd]; linear_combination J.v p ^ 2 * z2 p
  have hc2 : c^2 = J.v q ^ 2 := by rw [hcd]; linear_combination J.v q ^ 2 * z2 q
  have hH2 : H.R^2 = d + v^2 := by rw [H.radius, hH, hv2]; simp; ring
  have hJ2 : J.R^2 = d - 1 + b^2 + c^2 := by
    rw [J.radius, hJ, hb2, hc2, sum_pair hpq, card_pair hpq]; push_cast; ring
  obtain ⟨v1,v2⟩ := abs_lt.mp hv
  obtain ⟨b1,b2⟩ := abs_lt.mp hb
  obtain ⟨c1,c2⟩ := abs_lt.mp hc
  have hJ1 : 1 < J.R := J.one
  -- integrality
  obtain ⟨n1,k1⟩ := dot_split (J := J) (K := Z) (S := {p,q}) hJ.subset (by simp [hZ])
  rw [sum_pair hpq, card_pair hpq] at k1
  have m1 : J.R - b - c = ((d - 2*n1 : ℤ):ℝ) - r := by
    have := mJZ; unfold Meets at this; rw [k1] at this; push_cast at this ⊢; linarith
  obtain ⟨n,k2⟩ := dot_split (J := H) (K := Z) (S := {e}) hH.subset (by simp [hZ])
  rw [sum_singleton, card_singleton] at k2
  have m2 : H.R - v = ((d + 1 - 2*n : ℤ):ℝ) - r := by
    have := mHZ; unfold Meets at this; rw [k2] at this; push_cast at this ⊢; linarith
  have w1 := Speeds.window hr1 hr2 H.pos hH2 v1 v2
  have w2 := Speeds.window (c := -v) hr1 hr2 H.pos (by rw [neg_sq]; exact hH2) (by linarith) (by linarith)
  have wD1 : r - 1 < ((d + 1 - 2*n : ℤ):ℝ) - r := m2 ▸ w1.1
  have wD2 : ((d + 1 - 2*n : ℤ):ℝ) - r < r + 1 := m2 ▸ w1.2
  -- the velocity
  by_contra hne
  have e1 := pair_eq hpq hJ hs hZa nJZ
  have e2 := pair_eq hpq hJ hs hHa nJH
  have e3 := pair_rad hpq hJ hs
  set hp := H.v p * Z.v p with hpd
  set hq := H.v q * Z.v q with hqd
  have x1 : (1 - hp) * (Z.v p * J.a p) + (1 - hq) * (Z.v q * J.a q) = 0 := by
    rw [hpd, hqd]
    linear_combination e1 - e2 - J.a p * H.v p * z2 p - J.a q * H.v q * z2 q
  have x2 : (J.R - b) * (Z.v p * J.a p) + (J.R - c) * (Z.v q * J.a q) = 0 := by
    rw [hbd, hcd]
    linear_combination J.R * e1 + e3 - J.a p * J.v p * z2 p - J.a q * J.v q * z2 q
  have hdet : (1 - hp) * (J.R - c) = (1 - hq) * (J.R - b) := by
    by_contra hx
    have hx' := sub_ne_zero.mpr hx
    have y1 : Z.v p * J.a p = 0 := by
      refine (mul_eq_zero.mp ?_).resolve_left hx'
      linear_combination (J.R - c) * x1 - (1 - hq) * x2
    have y2 : Z.v q * J.a q = 0 := by
      refine (mul_eq_zero.mp ?_).resolve_left hx'
      linear_combination (1 - hp) * x2 - (J.R - b) * x1
    have nz : ∀ k, Z.v k ≠ 0 := fun k h => by have := z2 k; rw [h] at this; norm_num at this
    exact hne (pair_zero hpq hJ hs ((mul_eq_zero.mp y1).resolve_left (nz p))
      ((mul_eq_zero.mp y2).resolve_left (nz q)))
  have sq' : hq = 1 ∨ hq = -1 := mul_sign (sign (by simp [hH, Ne.symm heq])) (zs q)
  by_cases hep : e = p
  · subst hep
    obtain ⟨n2,k3⟩ := dot_split (J := J) (K := H) (S := {e,q}) hJ.subset (by rw [hH]; simp)
    rw [sum_pair hpq, card_pair hpq] at k3
    have t1 : J.v e * H.v e = v * b := by rw [hvd, hbd]; linear_combination -(J.v e * H.v e) * z2 e
    have t2 : J.v q * H.v q = c * hq := by rw [hcd, hqd]; linear_combination -(J.v q * H.v q) * z2 q
    have mm := mJH
    unfold Meets at mm
    rw [k3, t1, t2] at mm
    rcases sq' with h1 | h1
    · rw [h1, sub_self, zero_mul] at hdet
      change (1 - v) * _ = 0 at hdet
      rcases mul_eq_zero.mp hdet with h | h <;> linarith
    · rw [h1] at hdet mm
      refine Pair.shared hB (b := b) (c := c) (R := J.R) (v := v) (q := H.R) (D₁ := d - 2*n1) (D := d+1-2*n) (B := d - 2*n2)
        hb hc hv J.pos hJ2 H.pos hH2 m1 m2 ⟨-n,by ring⟩ ?_ ?_ wD1 wD2 ?_
      · push_cast at mm ⊢; linarith
      · change (1 - v) * _ = _ at hdet; linarith
      · -- `H.R > r - 1`
        have := H.pos
        have h3 : (r-1)^2 < H.R^2 := by rw [hH2]; nlinarith [sq_nonneg v]
        exact lt_of_pow_lt_pow_left₀ 2 this.le h3
  · have sp' : hp = 1 ∨ hp = -1 := mul_sign (sign (by simp [hH, Ne.symm hep])) (zs p)
    have hnm : e ∉ ({p,q} : Finset (Fin d)) := by simp [hep, heq]
    obtain ⟨n2,k3⟩ := dot_split (J := J) (K := H) (S := insert e {p,q}) (by rw [hJ]; exact subset_insert _ _)
      (by rw [hH]; simp)
    rw [sum_insert hnm, sum_pair hpq, card_insert_of_notMem hnm, card_pair hpq] at k3
    have t0 : J.v e * H.v e = (J.v e * Z.v e) * v := by rw [hvd]; linear_combination -(J.v e * H.v e) * z2 e
    have t1 : J.v p * H.v p = b * hp := by rw [hbd, hpd]; linear_combination -(J.v p * H.v p) * z2 p
    have t2 : J.v q * H.v q = c * hq := by rw [hcd, hqd]; linear_combination -(J.v q * H.v q) * z2 q
    have se : J.v e * Z.v e = 1 ∨ J.v e * Z.v e = -1 := mul_sign (sign (by rw [hJ]; exact hnm)) (zs e)
    have mm := mJH
    unfold Meets at mm
    rw [k3, t0, t1, t2] at mm
    rcases sp' with h1 | h1 <;> rcases sq' with h2 | h2 <;> rw [h1, h2] at hdet mm
    · have hpar : ∃ m : ℤ, J.R + H.R - b - c - (J.v e * Z.v e) * v - (J.R - b - c + r) = 2*m - 1 :=
        ⟨n1 - n2,by rw [m1]; push_cast at mm ⊢; linarith⟩
      obtain ⟨m,hm⟩ := hpar
      have h3 : -1 < (2*m - 1 : ℝ) ∧ (2*m - 1 : ℝ) < 1 := by
        rw [← hm]
        rcases se with h | h <;> rw [h] <;> constructor <;> linarith [w1.1, w1.2, w2.1, w2.2]
      have h4 : -1 < 2*m - 1 := by exact_mod_cast h3.1
      have h5 : 2*m - 1 < 1 := by exact_mod_cast h3.2
      omega
    · linarith
    · linarith
    · have hbc : c = b := by linarith
      rw [hbc] at m1 hJ2 mm
      rcases se with h | h <;> rw [h] at mm
      · refine Pair.opposite_same hB (b := b) (R := J.R) (D₁ := d - 2*n1) (E := -2 - 2*n2 + 2*n) hb
          ⟨-1 - n2 + n,by ring⟩ ⟨-n1,by ring⟩ (by linarith) (by linarith) ?_
        have := m2
        push_cast at mm this ⊢; linarith
      · refine Pair.opposite_other hB (b := b) (R := J.R) (v := v) (q := H.R) (D₁ := d - 2*n1) (D := d+1-2*n)
          (B := d - 1 - 2*n2) hb hv J.pos (by linarith) H.pos hH2 (by linarith) m2 ?_ wD1 wD2 (by linarith [w2.1])
        push_cast at mm ⊢; linarith

/-- A point with two free entries that touches a cap and a point with one free entry, both fixed
and touching each other, is fixed to first order. -/
theorem two_first (hd : 8 ≤ d) (ho : ¬ Values.OddSquare d) {e p q : Fin d} (hpq : p ≠ q)
    (hZ : Z.free = ∅) (hH : H.free = {e}) (hJ : J.free = {p,q}) (hZa : Z.a = 0) (hHa : H.a = 0)
    (hs : J.Still) (mJZ : J.Meets Z) (mJH : J.Meets H) (mHZ : H.Meets Z) (nJZ : J.Meets1 Z) (nJH : J.Meets1 H) :
    J.a = 0 := by
  by_cases h : e = q
  · exact two_first' hd ho hpq.symm (by rw [h]; exact hpq.symm) hZ hH (by rw [hJ, pair_comm]) hZa hHa hs
      mJZ mJH mHZ nJZ nJH
  · exact two_first' hd ho hpq h hZ hH hJ hZa hHa hs mJZ mJH mHZ nJZ nJH

/-- The same point is fixed when the equations hold to second order; every dimension from eight on. -/
theorem two_second (hd : 8 ≤ d) {e p q : Fin d} (hpq : p ≠ q)
    (hZ : Z.free = ∅) (hH : H.free = {e}) (hJ : J.free = {p,q}) (hZa : Z.a = 0) (hHa : H.a = 0)
    (hZc : Z.c = 0) (hHc : H.c = 0) (hs : J.Still) (hs2 : J.Still2) (mJZ : J.Meets Z) (mJH : J.Meets H)
    (nJZ : J.Meets1 Z) (nJH : J.Meets1 H) (sJZ : J.Meets2 Z) (sJH : J.Meets2 H) : J.a = 0 := by
  refine two_a hpq hJ hs hs2 hZa hZc hHa hHc nJZ sJZ nJH sJH ?_
  by_contra! hsame
  obtain ⟨h1,h2⟩ := hsame
  have zs : ∀ k, |Z.v k| = 1 := fun k => by
    by_contra h; exact absurd (mem_free.mpr h) (by simp [hZ])
  have hep : e ≠ p := fun h => by
    have : |H.v p| < 1 := inside (by simp [hH, h])
    rw [← h1, zs] at this; exact lt_irrefl _ this
  have heq : e ≠ q := fun h => by
    have : |H.v q| < 1 := inside (by simp [hH, h])
    rw [← h2, zs] at this; exact lt_irrefl _ this
  have hnm : e ∉ ({p,q} : Finset (Fin d)) := by simp [hep, heq]
  obtain ⟨n1,k1⟩ := dot_split (J := J) (K := Z) (S := {p,q}) hJ.subset (by simp [hZ])
  rw [sum_pair hpq, card_pair hpq] at k1
  obtain ⟨n2,k3⟩ := dot_split (J := J) (K := H) (S := insert e {p,q}) (by rw [hJ]; exact subset_insert _ _)
    (by rw [hH]; simp)
  rw [sum_insert hnm, sum_pair hpq, card_insert_of_notMem hnm, card_pair hpq] at k3
  have m1 := mJZ
  have m2 := mJH
  unfold Meets at m1 m2
  rw [k1] at m1
  rw [k3, ← h1, ← h2] at m2
  have hr2 := cap_radius hZ
  have hv : |H.v e| < 1 := inside (by simp [hH])
  obtain ⟨v1,v2⟩ := abs_lt.mp hv
  have hH2 : H.R^2 = d + H.v e ^ 2 := by rw [H.radius, hH]; simp; ring
  have w1 := Speeds.window Z.one hr2 H.pos hH2 v1 v2
  have w2 := Speeds.window (c := -H.v e) Z.one hr2 H.pos (by rw [neg_sq]; exact hH2) (by linarith) (by linarith)
  have hm : H.R - J.v e * H.v e - Z.R = 2*((n1:ℤ) - n2 : ℤ) - 1 := by push_cast at m1 m2 ⊢; linarith
  have h3 : -1 < (2*((n1:ℤ) - n2 : ℤ) - 1 : ℝ) ∧ (2*((n1:ℤ) - n2 : ℤ) - 1 : ℝ) < 1 := by
    rw [← hm]
    rcases sign (J := J) (k := e) (by rw [hJ]; exact hnm) with h | h <;> rw [h] <;>
      constructor <;> linarith [w1.1, w1.2, w2.1, w2.2]
  have h4 : -1 < 2*((n1:ℤ) - n2) - 1 := by exact_mod_cast h3.1
  have h5 : 2*((n1:ℤ) - n2) - 1 < 1 := by exact_mod_cast h3.2
  omega

#print axioms two_first
#print axioms two_second

end ContactProofs.PaperA.Jet
