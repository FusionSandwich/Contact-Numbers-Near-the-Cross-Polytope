/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FindMotif
import ContactProofs.PaperA.CompleteThree

/-! # Reconstruction with no prescribed graph, `2d+3` points -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA.Tol

set_option maxRecDepth 8000
variable {d : ℕ} {δ : ℝ} {X : Finset (E d)}

set_option maxHeartbeats 1000000 in
/-- The same with a smaller tolerance: some `2d` points form a motif when `n = 2d+j`, `j ≤ 3`, and there are few missing pairs.
Here `w` is the inverse square root of `n`. -/
theorem find_motif_small {j : ℕ} (hd : 200 ≤ d) (hj1 : 1 ≤ j) (hj3 : j ≤ 3) {w : ℝ} (hw0 : 0 < w)
    (hw : (2*d+j)*w^2 = 1) (hX : Separated X) (hn : X.card = 2*d+j)
    (hc : X.card*X.card - X.card ≤ 2*shortPairs (w^70/10^38) X + (2*((j+1)*d)+4)) :
    ∃ q : Fin d → Bool → E d, Motif (5*(d*(9/10^9*w^13))) q ∧ points q ⊆ X := by
  obtain ⟨p,hpv⟩ : ∃ p : X → E d, p = Subtype.val := ⟨_,rfl⟩
  have hp : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j) := by rw [hpv]; exact sep_val hX
  have hcard : Fintype.card X = 2*d+j := by rw [Fintype.card_coe, hn]
  have hcR : ((Fintype.card X : ℕ):ℝ) = 2*d+j := by rw [hcard]; push_cast; ring
  have hXR : (X.card:ℝ) = 2*d+j := by rw [hn]; push_cast; ring
  have hdR : (200:ℝ) ≤ d := by exact_mod_cast hd
  have hjR : (1:ℝ) ≤ j := by exact_mod_cast hj1
  set N : ℝ := 2*d+j with hN
  have hN400 : 400 ≤ N := by linarith
  have hw1 : w ≤ 1/20 := by
    refine (pow_le_pow_iff_left₀ hw0.le (by norm_num) two_ne_zero).mp ?_
    nlinarith [sq_nonneg w]
  have hw1' : w ≤ 1 := by linarith
  have mono : ∀ j k, j ≤ k → w^k ≤ w^j := fun j k h => pow_le_pow_of_le_one hw0.le hw1' h
  have pos : ∀ k, 0 < w^k := fun k => pow_pos hw0 k
  have low : ∀ k, N*w^(k+2) = w^k := fun k => by rw [pow_add]; linear_combination w^k * hw
  set D : ℝ := w^70/10^38 with hD
  have hD0 : 0 < D := by positivity
  have hND : N*D = w^68/10^38 := by rw [hD, mul_div_assoc', low 68]
  have hNND : N^2*D = w^66/10^38 := by
    have : N^2*D = N*(N*D) := by ring
    rw [this, hND, mul_div_assoc', low 66]
  have le1 : ∀ k, w^k ≤ 1 := fun k => pow_le_one₀ hw0.le hw1'
  have hnδ : (Fintype.card X:ℝ)*D < 1 := by rw [hcR, hND]; linarith [le1 68]
  have hn2 : 2 < Fintype.card X := by omega
  have he : e2 D p univ ≤ 2*((j+1)*d)+4 := by
    have h1 := missing_count D X
    rw [← hpv] at h1
    omega
  obtain ⟨Y,hYw,hYc⟩ := weak_large hD0 hp hn2
  have hq : 2*d + 10*j ≤ 10*(Y.card - d) + 64 ∧ 37 ≤ Y.card - d := by
    clear * - hYc he hcard hd hj1 hj3
    rw [hcard] at hYc
    interval_cases j <;> omega
  have hb := hYw.below hD0.le hp
  rw [hcR] at hb
  obtain ⟨o,ho⟩ := spherical_of_below hp (by omega) hb
  set τ := 2*N^2*D + N*D with hτ
  have hτe : τ = 2*(w^66/10^38) + w^68/10^38 := by rw [hτ, mul_assoc, hNND, hND]
  have hτ0 : 0 ≤ τ := by positivity
  have hNτ : N*τ = 2*(w^64/10^38) + w^66/10^38 := by
    rw [hτe, mul_add, ← low 64, ← low 66]; ring
  have a1 := mono 64 66 (by norm_num)
  have a2 := mono 64 68 (by norm_num)
  have a3 := mono 64 70 (by norm_num)
  -- first round
  have hy1 : (3/10^19*w^32)^2 = 9/10^38*w^64 := by ring
  obtain ⟨Z,hYZ,hZ,hZc⟩ := round (y := 3/10^19*w^32) ho hτ0 hD0.le (by positivity) hp (by omega)
    (by rw [hcR, hy1, mul_assoc, hNτ, hND]; linarith [pos 64])
    (by rw [hy1, hτe]; linarith [pos 64]) (by rw [hy1, hD]; linarith [pos 64])
    (by rw [hy1]; linarith [le1 64])
  have hNZ : N*(3*(3/10^19*w^32)) = 9/10^19*w^30 := by rw [← low 30]; ring
  have hNNZ : N*(4*N*(3*(3/10^19*w^32)) + N*D) = 36/10^19*w^28 + w^66/10^38 := by
    rw [mul_assoc 4, hNZ, mul_add, ← mul_assoc N N D, ← sq, hNND, ← low 28]; ring
  have hZ2 := spherical_card (δ := D) hZ (by positivity) hD0.le hp
    (by rw [hcR, hNNZ]; linarith [le1 28, le1 66])
  have hZY := card_le_card hYZ
  -- second round
  have b1 := mono 30 68 (by norm_num)
  have b2 := mono 30 70 (by norm_num)
  have b3 := mono 30 32 (by norm_num)
  have hy2 : (14/10^10*w^15)^2 = 196/10^20*w^30 := by ring
  have hZe := spherical_pairs (δ := D) hZ (by positivity) hD0.le hp
    (by rw [hcR, mul_assoc, hNZ, hND]; linarith [le1 30, le1 68])
  obtain ⟨Z',hZZ,hZ',hZc'⟩ := round (y := 14/10^10*w^15) hZ (by positivity) hD0.le (by positivity) hp
    (by omega) (by rw [hcR, hy2, mul_assoc, hNZ, hND]; linarith [pos 30])
    (by rw [hy2]; linarith [pos 30]) (by rw [hy2, hD]; linarith [pos 30])
    (by rw [hy2]; linarith [le1 30])
  have hNZ' : N*(3*(14/10^10*w^15)) = 42/10^10*w^13 := by rw [← low 13]; ring
  have hNNZ' : N*(4*N*(3*(14/10^10*w^15)) + N*D) = 168/10^10*w^11 + w^66/10^38 := by
    rw [mul_assoc 4, hNZ', mul_add, ← mul_assoc N N D, ← sq, hNND, ← low 11]; ring
  have hZ'2 := spherical_card (δ := D) hZ' (by positivity) hD0.le hp
    (by rw [hcR, hNNZ']; linarith [le1 11, le1 66])
  -- the count
  have hZ'e : Z'.card = 2*d := by
    rw [hcard] at hZc hZc'
    clear hNNZ hNNZ' hNZ hNZ' hy1 hy2 hD hND hNND hτe hNτ low mono pos le1
    have e1 : 2*d + j ≤ Z.card + 21 := by
      by_contra! hx
      have h1 : 22*(Y.card - d) ≤ (2*d + j - Z.card)*(Y.card - d) :=
        Nat.mul_le_mul_right _ (by omega)
      interval_cases j <;> omega
    by_contra hx
    have h2 : (j+1)*(Z.card - d) ≤ (2*d + j - Z'.card)*(Z.card - d) :=
      Nat.mul_le_mul_right _ (by omega)
    interval_cases j <;> omega
  have c1 := mono 13 68 (by norm_num)
  have hdw : (d:ℝ)*w^2 ≤ 1/2 := by nlinarith [sq_nonneg w]
  refine motif_of_spherical (by omega) hD0.le hX hZ'e (hpv ▸ hZ') (by positivity) ?_ ?_ ?_
  · rw [hXR, mul_assoc, hNZ', hND]; linarith [pos 13]
  · have h1 : ((d:ℝ)*w^2)^2 ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
    have h2 : (d:ℝ)^2*(9/10^9*w^13) = 9/10^9*(((d:ℝ)*w^2)^2*w^9) := by ring
    have h3 : ((d:ℝ)*w^2)^2*w^9 ≤ 1 := mul_le_one₀ h1 (pos 9).le (le1 9)
    rw [h2]; linarith
  · have h1 : 1*(w^13) ≤ d*w^13 := mul_le_mul_of_nonneg_right (by linarith) (pos 13).le
    have h2 := mono 13 70 (by norm_num)
    rw [hD]; nlinarith



/-- Theorem `th:poly` for three added points. -/
theorem poly_three (hd : 200 ≤ d) (h0 : 0 ≤ δ) (hδ : δ ≤ 1/(10^38*(2*d+3)^35)) (hX : Separated X)
    (hn : X.card = 2*d+3) (hc : threeMoreValue d ≤ shortPairs δ X) :
    shortPairs δ X = threeMoreValue d ∧ ∃ q : Fin d → Bool → E d, Motif δ q ∧ points q ⊆ X ∧
      Recovered δ (20000*(d*Real.sqrt d)*δ) X := by
  have hdR : (200:ℝ) ≤ d := by exact_mod_cast hd
  set w : ℝ := (Real.sqrt (2*d+(3:ℕ)))⁻¹ with hw
  have hw0 : 0 < w := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hw2 : w^2 = (2*(d:ℝ)+(3:ℕ))⁻¹ := by rw [hw, inv_pow, Real.sq_sqrt (by positivity)]
  have hwn : (2*(d:ℝ)+(3:ℕ))*w^2 = 1 := by rw [hw2]; exact mul_inv_cancel₀ (by positivity)
  have hD : 1/(10^38*(2*(d:ℝ)+3)^35) = w^70/10^38 := by
    have : w^70 = ((2*(d:ℝ)+(3:ℕ))⁻¹)^35 := by rw [← hw2]; ring
    rw [this, inv_pow]; push_cast; field_simp
  rw [hD] at hδ
  have hle1 := hc.trans (shortPairs_mono hδ)
  obtain ⟨q,hq,hsub⟩ := find_motif_small hd (by norm_num) le_rfl hw0 hwn hX hn (by
    rw [hn]
    have h1 : (2*d+3)*(2*d+3) = 4*d^2 + 12*d + 9 := by ring
    have h2 : 2*d^2 + d + 1 ≤ threeMoreValue d := by unfold threeMoreValue; split_ifs <;> omega
    omega)
  push_cast at hwn
  have hw1 : w ≤ 1 := by
    refine (pow_le_pow_iff_left₀ hw0.le (by norm_num) two_ne_zero).mp ?_
    nlinarith [sq_nonneg w]
  set δ' := 5*((d:ℝ)*(9/10^9*w^13)) with hδ'
  have pos : ∀ k, 0 < w^k := fun k => pow_pos hw0 k
  have hDδ : w^70/10^38 ≤ δ' := by
    have h1 : 1*(w^13) ≤ d*w^13 := mul_le_mul_of_nonneg_right (by linarith) (pos 13).le
    have h2 : w^70 ≤ w^13 := pow_le_pow_of_le_one hw0.le hw1 (by norm_num)
    rw [hδ']; nlinarith
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) d)
  have hsmall : 10^9*(((d:ℝ)+1)^4*(d*Real.sqrt d)*δ') ≤ 1 := by
    have h1 : (d:ℝ)*w^2 ≤ 1/2 := by nlinarith [sq_nonneg w]
    have h1' : ((d:ℝ)+1)*w^2 ≤ 1/2 := by nlinarith [sq_nonneg w]
    have h2 : (((d:ℝ)+1)*w^2)^4 ≤ (1/2)^4 := pow_le_pow_left₀ (by positivity) h1' 4
    have h3 : Real.sqrt d*w ≤ 71/100 := by
      refine (pow_le_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero).mp ?_
      rw [mul_pow, hs2]; linarith
    have h4 : (((d:ℝ)+1)*w^2)^4*((d*w^2)*(d*w^2)*(Real.sqrt d*w)) ≤ (1/2)^4*((1/2)*(1/2)*(71/100)) := by
      gcongr
    have h5 : 10^9*(((d:ℝ)+1)^4*(d*Real.sqrt d)*δ') =
        45*((((d:ℝ)+1)*w^2)^4*((d*w^2)*(d*w^2)*(Real.sqrt d*w))) := by
      rw [hδ']; ring
    rw [h5]; linarith
  have hle := hδ.trans hDδ
  have hd5 : 5 ≤ d := by omega
  have h1 := (complete_three hd5 (h0.trans hle) hsmall hq hX hn hsub).1
  have hq' := motif_down hle hX (h1.trans hc) hq hsub
  have hsmall' : 10^9*(((d:ℝ)+1)^4*(d*Real.sqrt d)*δ) ≤ 1 := by
    have : ((d:ℝ)+1)^4*(d*Real.sqrt d)*δ ≤ ((d:ℝ)+1)^4*(d*Real.sqrt d)*δ' :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    linarith
  obtain ⟨h2,h3⟩ := complete_three hd5 h0 hsmall' hq' hX hn hsub
  have h4 := le_antisymm h2 hc
  exact ⟨h4,q,hq',hsub,h3 h4⟩

#print axioms poly_three

end ContactProofs.PaperA.Tol
