/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.ShortFragment
import ContactProofs.PaperA.RobustTwo

/-! # The motif among `2d+1`, `2d+2` or `2d+3` points, from a count of short pairs -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA.Tol

variable {d : ℕ} {δ : ℝ} {X : Finset (E d)}

set_option maxHeartbeats 1000000 in
/-- Some `2d` points form a motif when `n = 2d+j`, `j ≤ 3`, and there are few missing pairs.
Here `w` is the inverse square root of `n`. -/
theorem find_motif {j : ℕ} (hd : 200 ≤ d) (hj1 : 1 ≤ j) (hj3 : j ≤ 3) {w : ℝ} (hw0 : 0 < w)
    (hw : (2*d+j)*w^2 = 1) (hX : Separated X) (hn : X.card = 2*d+j)
    (hc : X.card*X.card - X.card ≤ 2*shortPairs (w^46/10^34) X + (2*((j+1)*d)+4)) :
    ∃ q : Fin d → Bool → E d, Motif (5*(d*(9/10^8*w^7))) q ∧ points q ⊆ X := by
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
  set D : ℝ := w^46/10^34 with hD
  have hD0 : 0 < D := by positivity
  have hND : N*D = w^44/10^34 := by rw [hD, mul_div_assoc', low 44]
  have hNND : N^2*D = w^42/10^34 := by
    have : N^2*D = N*(N*D) := by ring
    rw [this, hND, mul_div_assoc', low 42]
  have le1 : ∀ k, w^k ≤ 1 := fun k => pow_le_one₀ hw0.le hw1'
  have hnδ : (Fintype.card X:ℝ)*D < 1 := by rw [hcR, hND]; linarith [le1 44]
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
  have hτe : τ = 2*(w^42/10^34) + w^44/10^34 := by rw [hτ, mul_assoc, hNND, hND]
  have hτ0 : 0 ≤ τ := by positivity
  have hNτ : N*τ = 2*(w^40/10^34) + w^42/10^34 := by
    rw [hτe, mul_add, ← low 40, ← low 42]; ring
  have a1 := mono 40 42 (by norm_num)
  have a2 := mono 40 44 (by norm_num)
  have a3 := mono 40 46 (by norm_num)
  -- first round
  have hy1 : (3/10^17*w^20)^2 = 9/10^34*w^40 := by ring
  obtain ⟨Z,hYZ,hZ,hZc⟩ := round (y := 3/10^17*w^20) ho hτ0 hD0.le (by positivity) hp (by omega)
    (by rw [hcR, hy1, mul_assoc, hNτ, hND]; linarith [pos 40])
    (by rw [hy1, hτe]; linarith [pos 40]) (by rw [hy1, hD]; linarith [pos 40])
    (by rw [hy1]; linarith [le1 40])
  have hNZ : N*(3*(3/10^17*w^20)) = 9/10^17*w^18 := by rw [← low 18]; ring
  have hNNZ : N*(4*N*(3*(3/10^17*w^20)) + N*D) = 36/10^17*w^16 + w^42/10^34 := by
    rw [mul_assoc 4, hNZ, mul_add, ← mul_assoc N N D, ← sq, hNND, ← low 16]; ring
  have hZ2 := spherical_card (δ := D) hZ (by positivity) hD0.le hp
    (by rw [hcR, hNNZ]; linarith [le1 16, le1 42])
  have hZY := card_le_card hYZ
  -- second round
  have b1 := mono 18 44 (by norm_num)
  have b2 := mono 18 46 (by norm_num)
  have b3 := mono 18 20 (by norm_num)
  have hy2 : (14/10^9*w^9)^2 = 196/10^18*w^18 := by ring
  have hZe := spherical_pairs (δ := D) hZ (by positivity) hD0.le hp
    (by rw [hcR, mul_assoc, hNZ, hND]; linarith [le1 18, le1 44])
  obtain ⟨Z',hZZ,hZ',hZc'⟩ := round (y := 14/10^9*w^9) hZ (by positivity) hD0.le (by positivity) hp
    (by omega) (by rw [hcR, hy2, mul_assoc, hNZ, hND]; linarith [pos 18])
    (by rw [hy2]; linarith [pos 18]) (by rw [hy2, hD]; linarith [pos 18])
    (by rw [hy2]; linarith [le1 18])
  have hNZ' : N*(3*(14/10^9*w^9)) = 42/10^9*w^7 := by rw [← low 7]; ring
  have hNNZ' : N*(4*N*(3*(14/10^9*w^9)) + N*D) = 168/10^9*w^5 + w^42/10^34 := by
    rw [mul_assoc 4, hNZ', mul_add, ← mul_assoc N N D, ← sq, hNND, ← low 5]; ring
  have hZ'2 := spherical_card (δ := D) hZ' (by positivity) hD0.le hp
    (by rw [hcR, hNNZ']; linarith [le1 5, le1 42])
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
  have c1 := mono 7 44 (by norm_num)
  have hdw : (d:ℝ)*w^2 ≤ 1/2 := by nlinarith [sq_nonneg w]
  refine motif_of_spherical (by omega) hD0.le hX hZ'e (hpv ▸ hZ') (by positivity) ?_ ?_ ?_
  · rw [hXR, mul_assoc, hNZ', hND]; linarith [pos 7]
  · have h1 : ((d:ℝ)*w^2)^2 ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
    have h2 : (d:ℝ)^2*(9/10^8*w^7) = 9/10^8*(((d:ℝ)*w^2)^2*w^3) := by ring
    have h3 : ((d:ℝ)*w^2)^2*w^3 ≤ 1 := mul_le_one₀ h1 (pos 3).le (le1 3)
    rw [h2]; linarith
  · have h1 : 1*(w^7) ≤ d*w^7 := mul_le_mul_of_nonneg_right (by linarith) (pos 7).le
    have h2 := mono 7 46 (by norm_num)
    rw [hD]; nlinarith


#print axioms find_motif

end ContactProofs.PaperA.Tol
