/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Align

/-! # Integer certificates for the conditioning of small arrangements -/

open Classical Finset Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA.Small.Table

variable {n m r : ℕ} (T : Table n)

/-- The weighted pairing of two integer-scaled fields. -/
theorem inner_field (x y : Fin n → Fin 3 → ℝ) :
    (T.N:ℝ) * ⟪(WithLp.toLp 2 fun i => T.vec (x i) : Vel 3 n), WithLp.toLp 2 fun i => T.vec (y i)⟫ =
      ∑ i, ∑ k, T.c k * (x i k * y i k) := by
  rw [PiLp.inner_apply, mul_sum]
  exact sum_congr rfl fun i _ => T.inner_vec _ _

/-- The coefficient of `x j l` in the contact equation of `(i,i')`. -/
def coeff (e : Fin n × Fin n) (j : Fin n) (l : Fin 3) : ℤ :=
  T.c l * (T.Y e.1 l - T.Y e.2 l) * ((if j = e.1 then 1 else 0) - if j = e.2 then 1 else 0)

theorem coeff_sum (e : Fin n × Fin n) (x : Fin n → Fin 3 → ℝ) : ∑ j, ∑ l, (T.coeff e j l : ℝ) * x j l =
    ∑ l, T.c l * (((T.Y e.1 l - T.Y e.2 l : ℤ) : ℝ) * (x e.1 l - x e.2 l)) := by
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  have h : ∀ j, (T.coeff e j l : ℝ) * x j l = T.c l * ((T.Y e.1 l - T.Y e.2 l : ℤ) : ℝ) *
      ((if j = e.1 then x j l else 0) - if j = e.2 then x j l else 0) := by
    intro j
    simp only [coeff]
    push_cast
    split_ifs <;> ring
  rw [sum_congr rfl fun j _ => h j, ← mul_sum, sum_sub_distrib, sum_ite_eq' univ e.1 (fun j => x j l),
    sum_ite_eq' univ e.2 (fun j => x j l)]
  simp only [mem_univ, if_true]
  ring

/-- An integer left inverse modulo the kernel gives a lower bound for the least positive singular value. -/
theorem conditioned (hs : ∀ i j, i ≠ j → (T.N:ℤ) ≤ T.sq i j) (F : Fin m → Fin n × Fin n) (hF : Function.Injective F)
    (hE : ∀ e, (F e).1 < (F e).2 ∧ T.sq (F e).1 (F e).2 = T.N) (V : Fin r → Fin n → Fin 3 → ℤ)
    (hV : ∀ a i j, T.sq i j = T.N → ∑ k, (T.c k : ℤ) * ((T.Y i k - T.Y j k) * (V a i k - V a j k)) = 0)
    (R : Fin n → Fin 3 → Fin m → ℤ) (C : Fin n → Fin 3 → Fin r → ℤ) (Δ : ℤ) (hΔ : 0 < Δ)
    (hI : ∀ i k j l, (if i = j ∧ k = l then Δ else 0) =
      ∑ e, R i k e * T.coeff (F e) j l + ∑ a, C i k a * (T.c l * V a j l))
    (b : ℕ) (hb : T.N * ∑ i, ∑ k, T.c k * ∑ e, R i k e ^ 2 ≤ 4 * b * Δ^2)
    {β : ℝ} (hβ : β^2 * b ≤ 1) : Conditioned T.pt β := by
  intro z hz
  have hN : (0:ℝ) < T.N := by exact_mod_cast T.hN
  have hp := T.pt_sep hs
  set x := T.coord z.ofLp with hx
  have hzx : z = WithLp.toLp 2 fun i => T.vec (x i) := by
    ext1 i; exact (T.vec_coord z.ofLp i).symm
  -- orthogonality to the kernel
  have h1 : ∀ a, ∑ j, ∑ l, (T.c l * V a j l : ℝ) * x j l = 0 := by
    intro a
    have h2 : (WithLp.toLp 2 fun i => T.vec fun k => (V a i k : ℝ) : Vel 3 n) ∈ LinearMap.ker (edgeMap T.pt) := by
      rw [LinearMap.mem_ker, edgeMap_zero hp]
      intro i j hij
      refine (T.motion_iff (fun i => T.vec fun k => (V a i k : ℝ)) i j).mpr ?_
      have h3 := hV a i j ((T.pt_contact i j).mp hij)
      have h4 : ∀ i k, T.coord (fun i => T.vec fun k => (V a i k : ℝ)) i k = V a i k := fun i k =>
        T.coord_vec (fun i k => (V a i k : ℝ)) i k
      simp only [h4]
      exact_mod_cast h3
    have h3 := (Submodule.mem_orthogonal _ _).mp hz _ h2
    have h4 := T.inner_field (fun i k => (V a i k : ℝ)) x
    rw [← hzx, h3, mul_zero] at h4
    rw [h4]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  let y : Fin m → ℝ := fun e => ∑ j, ∑ l, (T.coeff (F e) j l : ℝ) * x j l
  have h5 : ∀ i k, (Δ:ℝ) * x i k = ∑ e, R i k e * y e := by
    intro i k
    have h6 : ∀ j l, (if i = j ∧ k = l then (Δ:ℝ) else 0) =
        ∑ e, (R i k e : ℝ) * T.coeff (F e) j l + ∑ a, (C i k a : ℝ) * (T.c l * V a j l) := by
      intro j l
      have := congrArg (Int.cast : ℤ → ℝ) (hI i k j l)
      push_cast at this
      exact this
    have h7 : ∑ j, ∑ l, (if i = j ∧ k = l then (Δ:ℝ) else 0) * x j l = Δ * x i k := by
      rw [sum_eq_single i, sum_eq_single k]
      · simp
      · intro l _ hl; simp [Ne.symm hl]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · simp
    rw [← h7]
    simp only [h6, add_mul, sum_add_distrib, sum_mul]
    have h8 : ∑ j, ∑ l, ∑ a, (C i k a : ℝ) * (T.c l * V a j l) * x j l = 0 := by
      have : ∀ j, ∑ l, ∑ a, (C i k a : ℝ) * (T.c l * V a j l) * x j l =
          ∑ a, ∑ l, (C i k a : ℝ) * (T.c l * V a j l) * x j l := fun j => sum_comm
      rw [sum_congr rfl fun j _ => this j, sum_comm]
      refine sum_eq_zero fun a _ => ?_
      rw [← mul_zero (C i k a : ℝ), ← h1 a, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum]; exact sum_congr rfl fun l _ => by ring
    have h9 : ∑ j, ∑ l, ∑ e, (R i k e : ℝ) * T.coeff (F e) j l * x j l = ∑ e, R i k e * y e := by
      have : ∀ j, ∑ l, ∑ e, (R i k e : ℝ) * T.coeff (F e) j l * x j l =
          ∑ e, ∑ l, (R i k e : ℝ) * T.coeff (F e) j l * x j l := fun j => sum_comm
      rw [sum_congr rfl fun j _ => this j, sum_comm]
      refine sum_congr rfl fun e _ => ?_
      simp only [y, mul_sum]
      exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => by ring
    rw [h8, h9, add_zero]
  -- the squared residual
  have h10 : 4 * ∑ e, y e ^ 2 ≤ T.N^2 * ‖edgeMap T.pt z‖^2 := by
    have h11 : ∀ e, T.N * edgeMap T.pt z (F e) = 2 * y e := by
      intro e
      have h12 : F e ∈ pairsL 0 T.pt := by
        rw [mem_pairsL]
        exact ⟨(hE e).1,(hp.contact (hE e).1.ne).mpr ((T.pt_contact _ _).mpr (hE e).2)⟩
      rw [edgeMap_apply, if_pos h12]
      have h13 : (T.N:ℝ) * ⟪T.pt (F e).1 - T.pt (F e).2, z (F e).1 - z (F e).2⟫ = y e := by
        rw [T.pt_sub]
        conv_lhs => rw [hzx]
        change (T.N:ℝ) * ⟪_, T.vec (x (F e).1) - T.vec (x (F e).2)⟫ = _
        rw [T.vec_sub, T.inner_vec]
        exact (T.coeff_sum (F e) x).symm
      linear_combination 2 * h13
    have h14 : ∑ e, edgeMap T.pt z (F e) ^ 2 ≤ ‖edgeMap T.pt z‖^2 := by
      rw [EuclideanSpace.real_norm_sq_eq, ← sum_image (f := fun a => edgeMap T.pt z a ^ 2) (s := univ) (g := F)
        fun a _ b _ h => hF h]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    calc 4 * ∑ e, y e ^ 2 = T.N^2 * ∑ e, edgeMap T.pt z (F e) ^ 2 := by
          rw [mul_sum, mul_sum]
          refine sum_congr rfl fun e _ => ?_
          rw [← mul_pow, h11]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h14 (by positivity)
  have h15 : (T.N:ℝ) * ‖z‖^2 = ∑ i, ∑ k, T.c k * x i k ^ 2 := by
    have := T.inner_field x x
    rw [← hzx, real_inner_self_eq_norm_sq] at this
    rw [this]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  have hΔ' : (0:ℝ) < Δ := by exact_mod_cast hΔ
  have h16 : (Δ:ℝ)^2 * (T.N * ‖z‖^2) ≤ (∑ i, ∑ k, T.c k * ∑ e, (R i k e : ℝ) ^ 2) * ∑ e, y e ^ 2 := by
    rw [h15, mul_sum, sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_le_sum fun k _ => ?_
    have h17 : (Δ * x i k)^2 ≤ (∑ e, (R i k e : ℝ) ^ 2) * ∑ e, y e ^ 2 := by
      rw [h5]; exact sum_mul_sq_le_sq_mul_sq _ _ _
    have h18 := mul_le_mul_of_nonneg_left h17 (Nat.cast_nonneg (α := ℝ) (T.c k))
    calc _ = T.c k * (Δ * x i k)^2 := by ring
      _ ≤ _ := h18.trans_eq (by ring)
  have h19 : (T.N:ℝ) * ∑ i, ∑ k, T.c k * ∑ e, (R i k e : ℝ) ^ 2 ≤ 4 * b * Δ^2 := by exact_mod_cast hb
  have hy : 0 ≤ ∑ e, y e ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h20 : ‖z‖^2 ≤ b * ‖edgeMap T.pt z‖^2 := by
    have h21 := mul_le_mul_of_nonneg_right h19 hy
    have h22 := mul_le_mul_of_nonneg_left h10 (by positivity : (0:ℝ) ≤ b * Δ^2)
    have h23 := mul_le_mul_of_nonneg_left h16 hN.le
    have h24 : ((Δ:ℝ)^2 * T.N^2) * ‖z‖^2 ≤ ((Δ:ℝ)^2 * T.N^2) * (b * ‖edgeMap T.pt z‖^2) := by nlinarith
    exact le_of_mul_le_mul_left h24 (by positivity)
  rcases le_or_gt β 0 with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg h (norm_nonneg _)).trans (norm_nonneg _)
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [mul_pow]
    have h25 := mul_le_mul_of_nonneg_left h20 (sq_nonneg β)
    have h26 := mul_le_mul_of_nonneg_right hβ (sq_nonneg ‖edgeMap T.pt z‖)
    linarith

#print axioms conditioned
end ContactProofs.PaperA.Small.Table
