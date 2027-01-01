/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.ShortSplit
import ContactProofs.PaperA.CompleteTwo

/-! # Reconstruction with no prescribed graph, `2d+2` points -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA.Tol

section count
variable {ι : Type*} [Fintype ι] {d : ℕ} {δ : ℝ} {p : ι → E d} {Y W : Finset ι}

theorem outside_count {q : ℕ} (hYW : Disjoint Y W) (h : ∀ w ∈ W, q ≤ (nb δ p Y w).card) :
    2*(W.card*q) + e2 δ p Y ≤ e2 δ p univ := by
  have h1 : ∑ y ∈ Y, (nb δ p W y).card = ∑ w ∈ W, (nb δ p Y w).card := by
    simp only [nb, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun w _ => sum_congr rfl fun y _ => ?_
    rw [dist_comm]
    simp only [ne_comm]
  have h2 : W.card*q ≤ ∑ w ∈ W, (nb δ p Y w).card := by
    rw [← smul_eq_mul]; exact card_nsmul_le_sum _ _ _ h
  have h3 : ∑ y ∈ Y, (nb δ p (Y ∪ W) y).card = e2 δ p Y + ∑ y ∈ Y, (nb δ p W y).card := by
    unfold e2
    rw [← sum_add_distrib]
    exact sum_congr rfl fun y _ => nb_union hYW y
  have h4 : ∑ w ∈ W, (nb δ p Y w).card ≤ ∑ w ∈ W, (nb δ p (Y ∪ W) w).card :=
    sum_le_sum fun w _ => card_le_card (nb_mono subset_union_left w)
  have h5 : ∑ i ∈ Y ∪ W, (nb δ p (Y ∪ W) i).card ≤ e2 δ p univ := by
    calc _ ≤ ∑ i ∈ Y ∪ W, (nb δ p univ i).card :=
          sum_le_sum fun i _ => card_le_card (nb_mono (subset_univ _) i)
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  rw [sum_union hYW] at h5
  omega

/-- One round of absorption. -/
theorem round {o : E d} {τ y : ℝ} (h : Spherical p Y o τ) (hτ : 0 ≤ τ) (h0 : 0 ≤ δ) (hy : 0 ≤ y)
    (hp : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j)) (hYd : d < Y.card)
    (h1 : 2*Fintype.card ι*τ + Fintype.card ι*δ ≤ y^2) (h2 : 2*τ ≤ y^2) (h3 : 2*δ ≤ y^2)
    (h4 : y^2 ≤ 1/4) : ∃ Z, Y ⊆ Z ∧ Spherical p Z o (3*y) ∧
      2*((Fintype.card ι - Z.card)*(Y.card - d)) + e2 δ p Y ≤ e2 δ p univ := by
  let Z := univ.filter fun z => z ∈ Y ∨ (nb δ p Y z).card < Y.card - d
  have hYZ : Y ⊆ Z := fun z hz => mem_filter.mpr ⟨mem_univ _,Or.inl hz⟩
  refine ⟨Z,hYZ,?_,?_⟩
  · have := absorb_all (Z := Z) h hτ h0 hp h1 h2 h3 h4 fun z hz hzY =>
      ((mem_filter.mp hz).2).resolve_left hzY
    rwa [Real.sqrt_sq hy] at this
  · have h5 := outside_count (Y := Y) (W := Zᶜ) (δ := δ) (p := p) (q := Y.card - d)
      (disjoint_of_subset_left hYZ disjoint_compl_right) fun w hw => by
        by_contra! hx
        exact mem_compl.mp hw (mem_filter.mpr ⟨mem_univ _,Or.inr hx⟩)
    rwa [card_compl] at h5

end count

variable {d : ℕ} {δ : ℝ} {X : Finset (E d)}

set_option maxHeartbeats 1000000 in
/-- Some `2d` points form a motif, `n = 2d+2`. Here `w` is the inverse square root of `n`. -/
theorem find_two (hd : 200 ≤ d) {w : ℝ} (hw0 : 0 < w) (hw : (2*d+2)*w^2 = 1)
    (hX : Separated X) (hn : X.card = 2*d+2) (hc : 2*d^2 ≤ shortPairs (w^46/10^34) X) :
    ∃ q : Fin d → Bool → E d, Motif (5*(d*(9/10^8*w^7))) q ∧ points q ⊆ X := by
  obtain ⟨p,hpv⟩ : ∃ p : X → E d, p = Subtype.val := ⟨_,rfl⟩
  have hp : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j) := by rw [hpv]; exact sep_val hX
  have hcard : Fintype.card X = 2*d+2 := by rw [Fintype.card_coe, hn]
  have hcR : ((Fintype.card X : ℕ):ℝ) = 2*d+2 := by rw [hcard]; push_cast; ring
  have hXR : (X.card:ℝ) = 2*d+2 := by rw [hn]; push_cast; ring
  have hdR : (200:ℝ) ≤ d := by exact_mod_cast hd
  set N : ℝ := 2*d+2 with hN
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
  have he : e2 D p univ ≤ 6*d+2 := by
    have h1 := missing_count D X
    rw [hn, ← hpv] at h1
    have h2 : (2*d+2)*(2*d+2) - (2*d+2) = 4*d^2 + 6*d + 2 := by
      have : (2*d+2)*(2*d+2) = 4*d^2+6*d+2 + (2*d+2) := by ring
      omega
    omega
  obtain ⟨Y,hYc,hYw⟩ := find_weak hD0 hp hn2 hnδ hd hcard he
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
    by_contra hx
    obtain ⟨i,hi⟩ : ∃ i, Z.card + i = 2*d+2 := ⟨2*d+2-Z.card,by omega⟩
    have e1 : 12*i ≤ 3*d+1 := by
      have h1 : i*12 ≤ (Fintype.card X - Z.card)*(Y.card - d) :=
        Nat.mul_le_mul (by omega) (by omega)
      clear hNNZ hNNZ' hNZ hNZ' hy1 hy2 hD hND hNND hτe hNτ low mono pos le1
      omega
    have e2 : 3*(Z.card - d) ≤ (Fintype.card X - Z'.card)*(Z.card - d) :=
      Nat.mul_le_mul_right _ (by omega)
    clear hNNZ hNNZ' hNZ hNZ' hy1 hy2 hD hND hNND hτe hNτ low mono pos le1
    omega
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

/-- Theorem `th:robust` (2). -/
theorem robust_two (hd : 200 ≤ d) (h0 : 0 ≤ δ) (hδ : δ ≤ 1/(10^34*(2*d+2)^23)) (hX : Separated X)
    (hn : X.card = 2*d+2) (hc : twoMoreValue d ≤ shortPairs δ X) :
    shortPairs δ X = twoMoreValue d ∧ ∃ q : Fin d → Bool → E d, Motif δ q ∧ points q ⊆ X ∧
      Recovered δ (20000*(d*Real.sqrt d)*δ) X ∧
      ((∀ y ∈ X \ points q, (shortTo δ (points q) y).card = d) → Recovered δ (51*d*δ) X) := by
  have hdR : (200:ℝ) ≤ d := by exact_mod_cast hd
  set w : ℝ := (Real.sqrt (2*d+2))⁻¹ with hw
  have hw0 : 0 < w := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hw2 : w^2 = (2*(d:ℝ)+2)⁻¹ := by rw [hw, inv_pow, Real.sq_sqrt (by positivity)]
  have hwn : (2*(d:ℝ)+2)*w^2 = 1 := by rw [hw2]; exact mul_inv_cancel₀ (by positivity)
  have hD : 1/(10^34*(2*(d:ℝ)+2)^23) = w^46/10^34 := by
    have : w^46 = ((2*(d:ℝ)+2)⁻¹)^23 := by rw [← hw2]; ring
    rw [this, inv_pow]; field_simp
  rw [hD] at hδ
  have hle1 : 2*d^2 ≤ twoMoreValue d := by unfold twoMoreValue; omega
  obtain ⟨q,hq,hsub⟩ := find_two hd hw0 hwn hX hn (hle1.trans (hc.trans (shortPairs_mono hδ)))
  have hw1 : w ≤ 1 := by
    refine (pow_le_pow_iff_left₀ hw0.le (by norm_num) two_ne_zero).mp ?_
    nlinarith [sq_nonneg w]
  set δ' := 5*((d:ℝ)*(9/10^8*w^7)) with hδ'
  have pos : ∀ k, 0 < w^k := fun k => pow_pos hw0 k
  have hDδ : w^46/10^34 ≤ δ' := by
    have h1 : 1*(w^7) ≤ d*w^7 := mul_le_mul_of_nonneg_right (by linarith) (pos 7).le
    have h2 : w^46 ≤ w^7 := pow_le_pow_of_le_one hw0.le hw1 (by norm_num)
    rw [hδ']; nlinarith
  have hs0 := Real.sqrt_nonneg (d:ℝ)
  have hs2 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) d)
  have hsmall : 10^7*((d:ℝ)^2*Real.sqrt d*δ') ≤ 1 := by
    have h1 : (d:ℝ)*w^2 ≤ 1/2 := by nlinarith [sq_nonneg w]
    have h2 : ((d:ℝ)*w^2)^3 ≤ (1/2)^3 := pow_le_pow_left₀ (by positivity) h1 3
    have h3 : Real.sqrt d*w ≤ 1 := by
      refine (pow_le_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero).mp ?_
      rw [mul_pow, hs2]; linarith
    have h4 : ((d:ℝ)*w^2)^3*(Real.sqrt d*w) ≤ (1/2)^3*1 :=
      mul_le_mul h2 h3 (by positivity) (by norm_num)
    have h5 : 10^7*((d:ℝ)^2*Real.sqrt d*δ') = 45/10*(((d:ℝ)*w^2)^3*(Real.sqrt d*w)) := by
      rw [hδ']; ring
    rw [h5]; linarith
  have hle := hδ.trans hDδ
  have h1 := (complete_two (by omega) (h0.trans hle) hsmall hq hX hn hsub).1
  have hq' := motif_down hle hX (h1.trans hc) hq hsub
  have hsmall' : 10^7*((d:ℝ)^2*Real.sqrt d*δ) ≤ 1 := by
    have : (d:ℝ)^2*Real.sqrt d*δ ≤ (d:ℝ)^2*Real.sqrt d*δ' := mul_le_mul_of_nonneg_left hle (by positivity)
    linarith
  obtain ⟨h2,h3⟩ := complete_two (by omega) h0 hsmall' hq' hX hn hsub
  have h4 := le_antisymm h2 hc
  exact ⟨h4,q,hq',hsub,h3 h4⟩

#print axioms robust_two

end ContactProofs.PaperA.Tol
