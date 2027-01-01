/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.SmallConditioning

/-! # Explicit displacement bounds at nine and ten balls (Corollary `cor:sitebounds`) -/

open Classical Finset Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d n f : ℕ}

theorem flexes_bot {p : Fin n → E d} (hp : SepL p) (h : RigidL p) : flexes p = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro u ⟨h1,h2⟩
  have h3 : u ∈ trivialSpace p := h u.ofLp ((edgeMap_zero hp).mp h2)
  have h4 := (Submodule.mem_orthogonal _ _).mp h1 u h3
  exact inner_self_eq_zero.mp h4

theorem norm_component (z : Vel d n) (i : Fin n) : ‖z i‖ ≤ ‖z‖ := PiLp.norm_apply_le z i

/-- Explicit linear bound at a rigid arrangement. -/
theorem site_linear {p : Fin n → E d} (hp : SepL p) (hr : RigidL p) (hn : 0 < n) {β : ℝ} (h0 : 0 < β)
    (hβ : Conditioned p β) {z : Vel d n} (hz : z ∈ aligned p) (hR : ‖z‖ ≤ β / (2 * Real.sqrt (2*n))) {δ : ℝ}
    (hδ : 0 ≤ δ) (h : ∀ a ∈ pairsL 0 p, |dist (p a.1 + z a.1) (p a.2 + z a.2) ^ 2 - 1| ≤ δ) (i : Fin n) :
    ‖z i‖ ≤ 2 * Real.sqrt (pairsL 0 p).card / β * δ := by
  refine (norm_component z i).trans ?_
  have h1 := local_bound_linear hp hn (flexes_bot hp hr) hβ hz hR
  have h2 : ‖residual p z‖ ≤ Real.sqrt (pairsL 0 p).card * δ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact residual_norm hp z h
  rw [div_mul_eq_mul_div, le_div_iff₀ h0]
  linarith

/-- Explicit square-root bound at a second-order rigid arrangement. -/
theorem site_quadratic {p : Fin n → E d} (hp : SepL p) {β κ : ℝ} (h0 : 0 < β) (hβ : Conditioned p β)
    (hκ : 0 < κ) (hκB : κ ≤ Real.sqrt (2*n))
    (hQ : ∀ u ∈ flexes p, ∀ w, κ * ‖u‖^2 ≤ ‖edgeForm (pairsL 0 p) u u + edgeMap p w‖)
    {z : Vel d n} (hz : z ∈ aligned p) (hR : ‖z‖ ≤ κ * β / (16 * Real.sqrt (2*n)^2)) {δ : ℝ}
    (hδ : 0 ≤ δ) (h : ∀ a ∈ pairsL 0 p, |dist (p a.1 + z a.1) (p a.2 + z a.2) ^ 2 - 1| ≤ δ) (i : Fin n) :
    ‖z i‖^2 ≤ 2 * Real.sqrt (pairsL 0 p).card / κ * δ := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_component z i) 2).trans ?_
  have h1 := local_bound_quadratic hp h0 hβ hκ hκB hQ hz hR
  have h2 : ‖residual p z‖ ≤ Real.sqrt (pairsL 0 p).card * δ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact residual_norm hp z h
  rw [div_mul_eq_mul_div, le_div_iff₀ hκ]
  linarith

/-- A bound for aligned displacements with small errors on the contacts gives the local estimate
from the number of short pairs. -/
theorem near_of_bound_explicit {p : Fin n → E d} (hp : SepL p) (hf : (pairsL 0 p).card = f) {R C α : ℝ} (hR : 0 < R)
    (h : ∀ z ∈ aligned p, ‖z‖ ≤ R → ∀ δ, 0 < δ →
      (∀ a ∈ pairsL 0 p, |dist (p a.1 + z a.1) (p a.2 + z a.2) ^ 2 - 1| ≤ δ) → ∀ i, ‖z i‖ ≤ C * δ^α) :
    ∃ δ₀ > 0, ∃ ρ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ r : Fin n → E d, SepL r → dist r p < ρ →
      f ≤ (pairsL δ r).card → ∃ q : Fin n → E d, SepL q ∧ (pairsL 0 q).card = f ∧
        pairsL δ r = pairsL 0 q ∧ ∀ i, dist (r i) (q i) ≤ C * δ ^ α := by
  -- a gap above the contact distance
  obtain ⟨γ,hγ,hgap⟩ : ∃ γ > 0, ∀ a : Fin n × Fin n, a.1 < a.2 → a ∉ pairsL 0 p → 1 + γ ≤ dist (p a.1) (p a.2) := by
    have h1 : ∀ a : Fin n × Fin n, ∃ g > 0, a.1 < a.2 → a ∉ pairsL 0 p → 1 + g ≤ dist (p a.1) (p a.2) := by
      intro a
      by_cases h2 : a.1 < a.2 ∧ a ∉ pairsL 0 p
      · refine ⟨dist (p a.1) (p a.2) - 1,?_,fun _ _ => by linarith⟩
        have h3 := hp _ _ h2.1.ne
        rcases h3.lt_or_eq with h4 | h4
        · linarith
        · exact absurd (mem_pairsL.mpr ⟨h2.1,(hp.contact h2.1.ne).mpr h4.symm⟩) h2.2
      · exact ⟨1,one_pos,fun h3 h4 => absurd ⟨h3,h4⟩ h2⟩
    choose g hg h2 using h1
    rcases (univ : Finset (Fin n × Fin n)).eq_empty_or_nonempty with he | hne
    · exact ⟨1,one_pos,fun a => absurd (mem_univ a) (by rw [he]; exact notMem_empty a)⟩
    · refine ⟨univ.inf' hne g,(lt_inf'_iff hne).mpr fun a _ => hg a,fun a h3 h4 => ?_⟩
      have := inf'_le g (mem_univ a)
      linarith [h2 a h3 h4]
  refine ⟨γ,hγ,min (γ/4) (R/(Real.sqrt n + 1)),by positivity,fun δ hδ hδ₀ r hr hd hcard => ?_⟩
  have hd1 : dist r p < γ/4 := hd.trans_le (min_le_left _ _)
  have hd2 : dist r p < R/(Real.sqrt n + 1) := hd.trans_le (min_le_right _ _)
  have hsub : pairsL δ r ⊆ pairsL 0 p := by
    intro a ha
    by_contra hna
    have hlt := (mem_pairsL.mp ha).1
    have h1 := hgap a hlt hna
    have h2 := (mem_pairsL.mp ha).2
    have h3 := dist_le_pi_dist r p a.1
    have h4 := dist_le_pi_dist r p a.2
    have h5 : dist (p a.1) (p a.2) ≤ dist (r a.1) (p a.1) + dist (r a.1) (r a.2) + dist (r a.2) (p a.2) := by
      have := dist_triangle4 (p a.1) (r a.1) (r a.2) (p a.2)
      rwa [dist_comm (p a.1) (r a.1)] at this
    have h6 : 1 + γ/2 < dist (r a.1) (r a.2) := by linarith
    nlinarith
  have heq : pairsL δ r = pairsL 0 p := eq_of_subset_of_card_le hsub (by rw [hf]; exact hcard)
  obtain ⟨g,z,hz,hg,hmin⟩ := exists_aligned r p
  have hzR : ‖z‖ ≤ R := by
    have h1 := hmin (IsometryEquiv.refl _)
    have h2 : spread (IsometryEquiv.refl _ ∘ r) p ≤ n * dist r p ^ 2 := by
      calc spread (IsometryEquiv.refl _ ∘ r) p ≤ ∑ _i : Fin n, dist r p ^ 2 :=
            sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (dist_le_pi_dist r p i) 2
        _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h3 : ‖z‖ ≤ Real.sqrt n * dist r p := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      exact h1.trans h2
    have h4 : Real.sqrt n * dist r p ≤ (Real.sqrt n + 1) * dist r p :=
      mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    rw [lt_div_iff₀ (by positivity)] at hd2
    linarith
  have hb := h z hz hzR δ hδ fun a ha => by
    rw [← hg, ← hg, g.dist_eq]
    rw [← heq] at ha
    have h1 := (mem_pairsL.mp ha).2
    have h2 := (sep_sq _ _).mp (hr a.1 a.2 (mem_pairsL.mp ha).1.ne)
    rw [abs_le]; constructor <;> linarith
  have hq : ∀ i j, dist (g.symm (p i)) (g.symm (p j)) = dist (p i) (p j) := fun i j => g.symm.dist_eq _ _
  have hpq : pairsL 0 (g.symm ∘ p) = pairsL 0 p := by
    ext a; rw [mem_pairsL, mem_pairsL]; simp only [Function.comp_apply, hq]
  refine ⟨g.symm ∘ p,fun i j hij => by simp only [Function.comp_apply, hq]; exact hp i j hij,
    by rw [hpq, hf],by rw [heq, hpq],fun i => ?_⟩
  rw [Function.comp_apply, ← g.dist_eq, g.apply_symm_apply, hg, dist_eq_norm, add_sub_cancel_left]
  exact hb i

theorem near_of_bound {p : Fin n → E d} (hp : SepL p) (hf : (pairsL 0 p).card = f) {R C α : ℝ} (hR : 0 < R)
    (h : ∀ z ∈ aligned p, ‖z‖ ≤ R → ∀ δ, 0 < δ →
      (∀ a ∈ pairsL 0 p, |dist (p a.1 + z a.1) (p a.2 + z a.2) ^ 2 - 1| ≤ δ) → ∀ i, ‖z i‖ ≤ C * δ^α) :
    NearL α f p := by
  obtain ⟨δ₀,h0,ρ,hρ,h1⟩ := near_of_bound_explicit hp hf hR h
  exact ⟨δ₀,h0,ρ,hρ,C,h1⟩

/-- Replacing a field by one that differs by a trivial field, at second order. -/
theorem bent_shift {p u v : Fin n → E d} (w : Fin n → E d) (ht : TrivialL p fun i => u i - v i) :
    ∃ w' : Fin n → E d, ∀ i j, ‖u i - u j‖^2 + 2 * ⟪p i - p j, w i - w j⟫ =
      ‖v i - v j‖^2 + 2 * ⟪p i - p j, w' i - w' j⟫ := by
  obtain ⟨b,W,hW,ht⟩ := ht
  refine ⟨fun i => w i - W (u i) + (1/2:ℝ) • W (W (p i)),fun i j => ?_⟩
  have hv : ∀ i, v i = u i - (b + W (p i)) := fun i => by
    have := ht i
    simp only at this
    rw [← this]; abel
  rw [hv i, hv j]
  set D := p i - p j
  set U := u i - u j
  have e1 : u i - (b + W (p i)) - (u j - (b + W (p j))) = U - W D := by
    simp only [U, D, map_sub]; abel
  have e2 : w i - W (u i) + (1/2:ℝ) • W (W (p i)) - (w j - W (u j) + (1/2:ℝ) • W (W (p j))) =
      (w i - w j) - W U + (1/2:ℝ) • W (W D) := by
    simp only [U, D, map_sub, smul_sub]; abel
  rw [e1, e2, norm_sub_sq_real U (W D), inner_add_right D, inner_sub_right D _ (W U), inner_smul_right]
  have e3 : ⟪D, W U⟫ = -⟪W D, U⟫ := by rw [skew_symm hW]; ring
  have e4 : ⟪D, W (W D)⟫ = -‖W D‖^2 := by
    have := skew_symm hW D (W D)
    rw [real_inner_self_eq_norm_sq] at this; linarith
  rw [e3, e4, real_inner_comm U (W D)]
  ring

namespace Small

def stress : Fin 21 → ℤ := ![2,-2,-3,-3,-3,-2,2,-3,0,0,-2,-2,3,-2,3,3,0,3,3,3,0]

theorem stress_null : ∀ j l, ∑ e, stress e * nine.coeff (nineEdges e) j l = 0 := by decide +kernel

theorem stress_value : ∑ e, stress e * ∑ k, (nine.c k : ℤ) *
    (flexTable (nineEdges e).1 k - flexTable (nineEdges e).2 k)^2 = 216 := by decide +kernel

theorem stress_norm : ∑ e, stress e ^ 2 = 118 := by decide +kernel

theorem flex_norm : ‖(WithLp.toLp 2 flexField : Vel 3 9)‖^2 = 9 := by
  have h1 := nine.inner_field (fun i k => (flexTable i k : ℝ)) (fun i k => flexTable i k)
  have h2 : ∑ i, ∑ k, (nine.c k : ℤ) * (flexTable i k * flexTable i k) = 324 := by decide +kernel
  have h3 : (∑ i, ∑ k, (nine.c k : ℝ) * ((flexTable i k : ℝ) * flexTable i k)) = 324 := by exact_mod_cast h2
  rw [h3] at h1
  change (36:ℕ) * ⟪(WithLp.toLp 2 flexField : Vel 3 9),WithLp.toLp 2 flexField⟫ = (324:ℝ) at h1
  rw [real_inner_self_eq_norm_sq] at h1
  push_cast at h1
  linarith

/-- The curvature constant `1/17` of the singular arrangement. -/
theorem nine_curvature : ∀ u ∈ flexes nine.pt, ∀ w,
    1/17 * ‖u‖^2 ≤ ‖edgeForm (pairsL 0 nine.pt) u u + edgeMap nine.pt w‖ := by
  rintro u ⟨h1,h2⟩ w
  obtain ⟨a,ha⟩ := nine_param u.ofLp (contactMap_zero.mpr ((edgeMap_zero nine_sep).mp h2))
  set s := a 6
  have hT := nine.triv_trivial fun j => a j.castSucc
  -- the norm
  have h3 : ‖u‖^2 = s * ⟪u,(WithLp.toLp 2 flexField : Vel 3 9)⟫ := by
    have h4 := (Submodule.mem_orthogonal _ _).mp h1 (WithLp.toLp 2 fun i => nine.vec (nine.triv (fun j => a j.castSucc) i)) hT
    have h5 : u = WithLp.toLp 2 (fun i => nine.vec (nine.triv (fun j => a j.castSucc) i)) + s • (WithLp.toLp 2 flexField : Vel 3 9) := by
      ext1 i
      have := congrFun ha i
      rw [nineMap_apply] at this
      exact this
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [show ⟪u,u⟫ = ⟪u,WithLp.toLp 2 (fun i => nine.vec (nine.triv (fun j => a j.castSucc) i)) +
      s • (WithLp.toLp 2 flexField : Vel 3 9)⟫ by rw [← h5]]
    rw [inner_add_right, real_inner_comm, h4, zero_add, inner_smul_right]
  have h4 : ‖u‖^2 ≤ 9 * s^2 := by
    have h5 := abs_real_inner_le_norm u (WithLp.toLp 2 flexField : Vel 3 9)
    have h6 : (‖u‖^2)^2 ≤ s^2 * (‖u‖^2 * 9) := by
      rw [h3, mul_pow, ← h3]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have := pow_le_pow_left₀ (abs_nonneg _) h5 2
      rwa [sq_abs, mul_pow, flex_norm] at this
    by_contra! h7
    have h8 : 0 < ‖u‖^2 := lt_of_le_of_lt (by positivity) h7
    nlinarith
  -- the pairing with the stress
  obtain ⟨w',hw⟩ := bent_shift (p := nine.pt) (u := u.ofLp) (v := fun i => s • flexField i) w.ofLp (by
    have h3 : (fun i => u.ofLp i - s • flexField i) = fun i => nine.vec (nine.triv (fun j => a j.castSucc) i) := by
      ext1 i; rw [ha, nineMap_apply, add_sub_cancel_right]
    rw [h3]; exact hT)
  set q := edgeForm (pairsL 0 nine.pt) u u + edgeMap nine.pt w with hq
  have hE : ∀ e, (nineEdges e).1 < (nineEdges e).2 ∧ nine.sq (nineEdges e).1 (nineEdges e).2 = nine.N := by decide +kernel
  have hF : Function.Injective nineEdges := by decide +kernel
  have h5 : ∀ e, 36 * q (nineEdges e) = s^2 * ∑ k, nine.c k *
      ((flexTable (nineEdges e).1 k - flexTable (nineEdges e).2 k : ℤ) : ℝ)^2 +
      2 * ∑ j, ∑ l, (nine.coeff (nineEdges e) j l : ℝ) * nine.coord w' j l := by
    intro e
    have ha : nineEdges e ∈ pairsL 0 nine.pt := by
      rw [mem_pairsL]
      exact ⟨(hE e).1,(nine_sep.contact (hE e).1.ne).mpr ((nine.pt_contact _ _).mpr (hE e).2)⟩
    have h6 : q (nineEdges e) = ‖s • flexField (nineEdges e).1 - s • flexField (nineEdges e).2‖^2 +
        2 * ⟪nine.pt (nineEdges e).1 - nine.pt (nineEdges e).2, w' (nineEdges e).1 - w' (nineEdges e).2⟫ := by
      rw [← hw, hq, PiLp.add_apply, edgeForm_apply, edgeMap_apply, if_pos ha, if_pos ha, real_inner_self_eq_norm_sq]
    have e1 : (36:ℕ) * ‖flexField (nineEdges e).1 - flexField (nineEdges e).2‖^2 = ∑ k, nine.c k *
        ((flexTable (nineEdges e).1 k - flexTable (nineEdges e).2 k : ℤ) : ℝ)^2 := by
      rw [flexField, flexField, Table.vec_sub, ← real_inner_self_eq_norm_sq]
      refine (nine.inner_vec _ _).trans (sum_congr rfl fun k _ => ?_)
      simp only [Pi.sub_apply]; push_cast; ring
    have e2 : (36:ℕ) * ⟪nine.pt (nineEdges e).1 - nine.pt (nineEdges e).2, w' (nineEdges e).1 - w' (nineEdges e).2⟫ =
        ∑ j, ∑ l, (nine.coeff (nineEdges e) j l : ℝ) * nine.coord w' j l := by
      rw [nine.coeff_sum]
      conv_lhs => rw [← nine.vec_coord w' (nineEdges e).1, ← nine.vec_coord w' (nineEdges e).2, Table.vec_sub, Table.pt_sub]
      exact nine.inner_vec _ _
    rw [h6, ← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← e1, ← e2]
    push_cast; ring
  have h6 : ∑ e, (stress e : ℝ) * q (nineEdges e) = 6 * s^2 := by
    have h7 : ∑ e, (stress e : ℝ) * (36 * q (nineEdges e)) = 216 * s^2 := by
      simp only [h5, mul_add, sum_add_distrib]
      have h8 : ∑ e, (stress e : ℝ) * (2 * ∑ j, ∑ l, (nine.coeff (nineEdges e) j l : ℝ) * nine.coord w' j l) = 0 := by
        have h9 : ∀ j l, ∑ e, (stress e : ℝ) * nine.coeff (nineEdges e) j l = 0 := by exact_mod_cast stress_null
        calc _ = 2 * ∑ e, ∑ j, ∑ l, (stress e : ℝ) * nine.coeff (nineEdges e) j l * nine.coord w' j l := by
              rw [mul_sum]
              refine sum_congr rfl fun e _ => ?_
              rw [mul_left_comm, mul_sum]
              congr 1
              refine sum_congr rfl fun j _ => ?_
              rw [mul_sum]; exact sum_congr rfl fun l _ => by ring
          _ = 2 * ∑ j, ∑ l, (∑ e, (stress e : ℝ) * nine.coeff (nineEdges e) j l) * nine.coord w' j l := by
              rw [sum_comm]
              congr 1
              refine sum_congr rfl fun j _ => ?_
              rw [sum_comm]
              exact sum_congr rfl fun l _ => by rw [sum_mul]
          _ = 0 := by simp [h9]
      have h10 : ∑ e, (stress e : ℝ) * ∑ k, (nine.c k : ℝ) *
          ((flexTable (nineEdges e).1 k - flexTable (nineEdges e).2 k : ℤ) : ℝ)^2 = 216 := by exact_mod_cast stress_value
      rw [h8, add_zero, ← h10, sum_mul]
      exact sum_congr rfl fun e _ => by ring
    have h8 : ∑ e, (stress e : ℝ) * (36 * q (nineEdges e)) = 36 * ∑ e, (stress e : ℝ) * q (nineEdges e) := by
      rw [mul_sum]; exact sum_congr rfl fun e _ => by ring
    linarith
  have h7 : (6 * s^2)^2 ≤ 118 * ‖q‖^2 := by
    rw [← h6]
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    have h8 : ∑ e, (stress e : ℝ)^2 = 118 := by exact_mod_cast stress_norm
    rw [h8]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [EuclideanSpace.real_norm_sq_eq, ← sum_image (f := fun a => q a ^ 2) (s := univ) (g := nineEdges)
      fun a _ b _ h => hF h]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  refine le_trans (b := 9/17 * s^2) (by linarith) (le_of_sq_le_sq ?_ (norm_nonneg _))
  nlinarith [sq_nonneg (s^2)]

theorem gap_of (T : Table n) (h : ∀ i j, i ≠ j → T.sq i j ≠ T.N → 37 * (T.N:ℤ) ≤ 36 * T.sq i j) :
    ∀ i j, i ≠ j → dist (T.pt i) (T.pt j) ≠ 1 → 1 + 1/80 < dist (T.pt i) (T.pt j) := by
  intro i j hij h1
  have hN : (0:ℝ) < T.N := by exact_mod_cast T.hN
  have h2 := h i j hij fun h => h1 ((T.pt_contact i j).mpr h)
  have h3 : 37 * (T.N:ℝ) ≤ 36 * T.sq i j := by exact_mod_cast h2
  rw [← T.dist_pt i j] at h3
  have h4 : 37 ≤ 36 * dist (T.pt i) (T.pt j)^2 := by
    have : (T.N:ℝ) * 37 ≤ T.N * (36 * dist (T.pt i) (T.pt j)^2) := by linarith
    exact le_of_mul_le_mul_left this hN
  by_contra! h5
  have := pow_le_pow_left₀ dist_nonneg h5 2
  norm_num at this
  linarith

/-- Corollary `cor:sitebounds`. -/
theorem site_bounds :
    (∀ z ∈ aligned nine.pt, ‖z‖ ≤ 1/9792 → ∀ δ, 0 ≤ δ →
      (∀ a ∈ pairsL 0 nine.pt, |dist (nine.pt a.1 + z a.1) (nine.pt a.2 + z a.2) ^ 2 - 1| ≤ δ) →
        ∀ i, ‖z i‖ ≤ 13 * Real.sqrt δ) ∧
    (∀ z ∈ aligned octa.pt, ‖z‖ ≤ 1 / Real.sqrt 7 / (2 * Real.sqrt (2*(9:ℕ))) → ∀ δ, 0 ≤ δ →
      (∀ a ∈ pairsL 0 octa.pt, |dist (octa.pt a.1 + z a.1) (octa.pt a.2 + z a.2) ^ 2 - 1| ≤ δ) →
        ∀ i, ‖z i‖ ≤ 25 * δ) ∧
    (∀ z ∈ aligned ten.pt, ‖z‖ ≤ 1 / Real.sqrt 10 / (2 * Real.sqrt (2*(10:ℕ))) → ∀ δ, 0 ≤ δ →
      (∀ a ∈ pairsL 0 ten.pt, |dist (ten.pt a.1 + z a.1) (ten.pt a.2 + z a.2) ^ 2 - 1| ≤ δ) →
        ∀ i, ‖z i‖ ≤ 32 * δ) ∧
    (∀ i j, i ≠ j → dist (nine.pt i) (nine.pt j) ≠ 1 → 1 + 1/80 < dist (nine.pt i) (nine.pt j)) ∧
    (∀ i j, i ≠ j → dist (octa.pt i) (octa.pt j) ≠ 1 → 1 + 1/80 < dist (octa.pt i) (octa.pt j)) ∧
    (∀ i j, i ≠ j → dist (ten.pt i) (ten.pt j) ≠ 1 → 1 + 1/80 < dist (ten.pt i) (ten.pt j)) := by
  have hs : ∀ m : ℕ, 0 < m → (1 / Real.sqrt m)^2 * m ≤ 1 := by
    intro m hm
    have : (0:ℝ) < m := by exact_mod_cast hm
    rw [div_pow, one_pow, Real.sq_sqrt this.le, one_div, inv_mul_cancel₀ this.ne']
  refine ⟨fun z hz hR δ hδ h i => ?_,fun z hz hR δ hδ h i => ?_,fun z hz hR δ hδ h i => ?_,
    gap_of nine (by decide +kernel),gap_of octa (by decide +kernel),gap_of ten (by decide +kernel)⟩
  · have h1 := site_quadratic nine_sep (β := 1/2) (κ := 1/17) (by norm_num) (nine_conditioned (by norm_num)) (by norm_num)
      (by rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num) nine_curvature hz
      (by rw [Real.sq_sqrt (by positivity)]; norm_num; norm_num at hR; exact hR) hδ h i
    rw [nine_card] at h1
    have h2 : Real.sqrt (21:ℕ) ≤ 169/34 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hδ]
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hδ)
    rw [div_le_iff₀ (by norm_num)]; linarith
  · have h1 := site_linear octa_sep octa_rigid (by norm_num) (β := 1 / Real.sqrt 7) (by positivity)
      (octa_conditioned (by exact_mod_cast hs 7 (by norm_num))) hz hR hδ h i
    rw [octa_card, show ((21:ℕ):ℝ) = 21 by norm_num] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hδ)
    rw [div_div_eq_mul_div, div_one, mul_assoc, ← Real.sqrt_mul (by positivity)]
    have : Real.sqrt (21*7) ≤ 25/2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    exact (mul_le_mul_of_nonneg_left this (by norm_num)).trans_eq (by norm_num)
  · have h1 := site_linear ten_sep ten_rigid (by norm_num) (β := 1 / Real.sqrt 10) (by positivity)
      (ten_conditioned (by exact_mod_cast hs 10 (by norm_num))) hz hR hδ h i
    rw [ten_card, show ((25:ℕ):ℝ) = 25 by norm_num] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hδ)
    rw [div_div_eq_mul_div, div_one, mul_assoc, ← Real.sqrt_mul (by positivity)]
    have : Real.sqrt (25*10) ≤ 32/2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    exact (mul_le_mul_of_nonneg_left this (by norm_num)).trans_eq (by norm_num)

/-- The local displacement rates of Section `sec:ninesingular`: exponent `1/2` at the singular
arrangement, and exponent one at the two regular ones. -/
theorem small_rates : NearL (1/2) 21 nine.pt ∧ NearL 1 21 octa.pt ∧ NearL 1 25 ten.pt := by
  obtain ⟨h1,h2,h3,_⟩ := site_bounds
  refine ⟨near_of_bound (C := 13) nine_sep nine_card (by norm_num : (0:ℝ) < 1/9792) fun z hz hR δ hδ h => ?_,
    near_of_bound (C := 25) octa_sep octa_card (R := 1 / Real.sqrt 7 / (2 * Real.sqrt (2*(9:ℕ)))) (by positivity) fun z hz hR δ hδ h => ?_,
    near_of_bound (C := 32) ten_sep ten_card (R := 1 / Real.sqrt 10 / (2 * Real.sqrt (2*(10:ℕ)))) (by positivity) fun z hz hR δ hδ h => ?_⟩
  · rw [← Real.sqrt_eq_rpow]; exact h1 z hz hR δ hδ.le h
  · rw [Real.rpow_one]; exact h2 z hz hR δ hδ.le h
  · rw [Real.rpow_one]; exact h3 z hz hR δ hδ.le h

#print axioms site_bounds
#print axioms small_rates
end Small
end ContactProofs.PaperA
