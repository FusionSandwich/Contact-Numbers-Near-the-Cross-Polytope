/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.SquareTheorem

/-! # Proposition `prop:projection` -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA.Square

variable {t n : ℕ}

theorem op_zero (y : E (dim t)) : op t 0 y = 0 := by rw [op, zero_smul]

/-- Speeds for which the residuals vanish except on the pairs of the last three additions. -/
theorem small_bend (ht : 2 ≤ t) : ∃ β : Fin 4 → ℝ, β 0 = 1 ∧
    bend (config t) (flex t β) (correction t 0 β) ≤ 4/t^4 := by
  have h0 : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  obtain ⟨β,ω,hβ,hω,hω1,hres⟩ := speeds ht
  refine ⟨β,hβ,?_⟩
  set K := (1/(2*(t:ℝ)^2))^2 with hK
  have hK0 : 0 ≤ K := sq_nonneg _
  have term : ∀ a ∈ (config t).offDiag, (if dist a.1 a.2 = 1 then
      (‖flex t β a.1 - flex t β a.2‖^2 + 2*⟪a.1 - a.2, correction t 0 β a.1 - correction t 0 β a.2⟫)^2 else 0) ≤
      ∑ i : Fin 4 × Fin 4, if a = (point t i.1, point t i.2) then K else 0 := by
    rintro ⟨y,z⟩ ha
    obtain ⟨hy,hz,-⟩ := mem_offDiag.mp ha
    have hnn : 0 ≤ ∑ i : Fin 4 × Fin 4, if (y,z) = (point t i.1, point t i.2) then K else 0 :=
      sum_nonneg fun i _ => by split_ifs <;> [exact hK0; exact le_rfl]
    dsimp only at hy hz ⊢
    split_ifs with hyz
    swap
    · exact hnn
    have zero : ∀ {r : ℝ}, |r| ≤ 24*0/(t:ℝ)^4 → r^2 = 0 := fun h => by
      rw [mul_zero, zero_div] at h
      rw [abs_nonpos_iff.mp h]; norm_num
    rcases (mem_config _).mp hy with g1 | ⟨k,rfl⟩ <;> rcases (mem_config _).mp hz with g2 | ⟨l,rfl⟩
    · rw [zero (residual_core ht le_rfl β g1 g2)]; exact hnn
    · rw [norm_sub_rev, ← neg_sub (point t l), ← neg_sub (correction t 0 β (point t l)), inner_neg_neg,
        zero (residual_mixed ht le_rfl β l g1 (by rw [dist_comm]; exact hyz))]
      exact hnn
    · rw [zero (residual_mixed ht le_rfl β k g2 hyz)]; exact hnn
    · have hkl : k ≠ l := fun h => by rw [h, dist_self] at hyz; norm_num at hyz
      have h1 := single_le_sum (f := fun i : Fin 4 × Fin 4 =>
        if (point t k, point t l) = (point t i.1, point t i.2) then K else 0)
        (fun i _ => by split_ifs <;> [exact hK0; exact le_rfl]) (mem_univ (k,l))
      dsimp only at h1
      rw [if_pos rfl] at h1
      refine le_trans ?_ h1
      rw [residual_points ht 0 β hkl]
      have h2 := hres k l hkl
      have h3 : 0 ≤ 8*ω/(t:ℝ)^2 ∧ 8*ω/(t:ℝ)^2 ≤ 1/(2*t^2) := by
        refine ⟨by positivity,?_⟩
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [pow_pos h0 2]
      rw [hK]
      refine sq_le_sq' ?_ ?_ <;> split_ifs at h2 ⊢ <;> simp only [mul_zero, zero_div, add_zero] at h2 ⊢ <;> linarith
  refine (sum_le_sum term).trans ?_
  rw [sum_comm]
  have h4 : ∀ i ∈ (univ : Finset (Fin 4 × Fin 4)), (∑ a ∈ (config t).offDiag,
      if a = (point t i.1, point t i.2) then K else 0) ≤ K := fun i _ => by
    rw [sum_ite_eq']; split_ifs <;> [exact le_rfl; exact hK0]
  refine (sum_le_sum h4).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, hK]
  field_simp; norm_num

/-- Proposition `prop:projection`: the least positive singular value is at least `1/3`, and the
second-order residual of the four free velocities has order `1/d`. -/
theorem projection (ht : 2 ≤ t) {p : Fin n → E (dim t)} (hp : SepL p) (hX : univ.image p = config t) :
    Conditioned p (1/3) ∧
    (∀ u ∈ flexes p, ∀ w, 1/(224*dim t) * ‖u‖^2 ≤ ‖edgeForm (pairsL 0 p) u u + edgeMap p w‖) ∧
    (∀ (β : Fin 4 → ℝ) (w : Vel (dim t) n), 1/(224*dim t) * ∑ i, β i^2 ≤
      ‖edgeForm (pairsL 0 p) (WithLp.toLp 2 fun i => flex t β (p i)) (WithLp.toLp 2 fun i => flex t β (p i)) + edgeMap p w‖) ∧
    ∃ (β : Fin 4 → ℝ) (w : Vel (dim t) n), β 0 = 1 ∧
      ‖edgeForm (pairsL 0 p) (WithLp.toLp 2 fun i => flex t β (p i)) (WithLp.toLp 2 fun i => flex t β (p i)) + edgeMap p w‖ ≤
        9/dim t * ∑ i, β i^2 := by
  have h2 : (2:ℝ) ≤ t := by exact_mod_cast ht
  have h0 : (0:ℝ) < t := by linarith
  have hd : (0:ℝ) < dim t := by exact_mod_cast (last t).pos
  refine ⟨label_conditioned ht hp hX,label_curvature ht hp hX,fun β w => ?_,?_⟩
  · obtain ⟨g,hg⟩ := extend_label hp.injective w.ofLp
    have hgw : (WithLp.toLp 2 fun i => g (p i) : Vel (dim t) n) = w := by ext1 i; exact hg i
    have h1 := bend_label hp (flex t β) g
    rw [hgw, hX] at h1
    have h3 := curvature ht (norm_nonneg _) h1.le
    have h5 := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin 4))) => h3 i
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
    push_cast at h5
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith
  · obtain ⟨β,hβ,hb⟩ := small_bend ht
    refine ⟨β,WithLp.toLp 2 fun i => correction t 0 β (p i),hβ,?_⟩
    have h1 := bend_label hp (flex t β) (correction t 0 β)
    rw [hX] at h1
    rw [h1] at hb
    have h3 : 1 ≤ ∑ i, β i^2 := by
      have := single_le_sum (f := fun i => β i^2) (fun i _ => sq_nonneg _) (mem_univ (0 : Fin 4))
      simp only [hβ] at this
      linarith
    have h4 : (dim t:ℝ) ≤ 25/4*t^2 := by
      have : (dim t : ℝ) = 4*t^2+4*t+1 := by exact_mod_cast dim_eq t
      rw [this]; nlinarith
    refine le_trans (b := (9:ℝ)/dim t) ?_ (le_mul_of_one_le_right (by positivity) h3)
    refine le_of_sq_le_sq ?_ (by positivity)
    have h5 : (2:ℝ)/t^4 ≤ (9/dim t)^2 := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (dim t:ℝ)^2 ≤ (25/4*t^2)^2 := pow_le_pow_left₀ hd.le h4 2
      nlinarith [pow_pos h0 4]
    have h6 : (4:ℝ)/t^4 = 2*(2/t^4) := by ring
    linarith

#print axioms projection

end ContactProofs.PaperA.Square
