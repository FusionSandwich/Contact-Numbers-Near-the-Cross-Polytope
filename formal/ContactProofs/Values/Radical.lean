/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Values.Raw
import ContactProofs.Statements

/-! Interpretation of the integer distance comparison. -/

open scoped RealInnerProductSpace
open Classical
namespace ContactProofs.Values.Cert

noncomputable section

def coord : (ts : List ℕ) → Row → Fin ts.length → ℝ
  | [], _ => Fin.elim0
  | _ :: _, [] => fun _ => 0
  | t :: ts, (a,b) :: xs => Fin.cons ((a : ℝ) + b * √(t : ℝ)) (coord ts xs)

def point (c : Data) (x : Row) : E c.roots.length :=
  WithLp.toLp 2 (fun i => coord c.roots x i / (c.den : ℝ))

private theorem sq_spec (r : ℕ) (ts : List ℕ) (x y : Row) (A B : ℤ)
    (h : sq r ts x y = some (A,B)) :
    ∑ i : Fin ts.length, (coord ts x i - coord ts y i)^2 =
      (A : ℝ) + B * √(r : ℝ) := by
  induction ts generalizing x y A B with
  | nil =>
    cases x <;> cases y <;> simp [sq] at h
    obtain ⟨rfl,rfl⟩ := h
    simp
  | cons t ts ih =>
    rcases x with _ | ⟨⟨a,b⟩,xs⟩
    · simp [sq] at h
    rcases y with _ | ⟨⟨c,e⟩,ys⟩
    · simp [sq] at h
    simp only [sq] at h
    split at h
    next ht =>
      cases hh : sq r ts xs ys with
      | none => simp [hh] at h
      | some p =>
        obtain ⟨U,V⟩ := p
        simp only [hh, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        change (∑ i : Fin (ts.length + 1),
          (coord (t :: ts) ((a,b) :: xs) i - coord (t :: ts) ((c,e) :: ys) i)^2) = _
        rw [Fin.sum_univ_succ]
        simp only [coord, Fin.cons_zero, Fin.cons_succ]
        rw [ih xs ys U V hh]
        push_cast
        have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) t)
        have hm : ((a : ℝ) - c) * (b - (e : ℝ)) * √(t : ℝ) =
            ((a : ℝ) - c) * (b - (e : ℝ)) * √(r : ℝ) := by
          rcases ht with htr | hz
          · rw [htr]
          · have h0 : ((a : ℝ) - c) * (b - (e : ℝ)) = 0 := by exact_mod_cast hz
            rw [h0, zero_mul, zero_mul]
        linear_combination ((b : ℝ) - e)^2 * hs + 2 * hm
    next => contradiction

private theorem sign_spec {r : ℕ} {A B : ℤ} {k : ℕ}
    (h : signTest r A B = some k) :
    (k = 1 ∧ (A : ℝ) + B * √(r : ℝ) = 0) ∨
    (k = 0 ∧ 0 < (A : ℝ) + B * √(r : ℝ)) := by
  have hs : ((B : ℝ) * √(r : ℝ))^2 = ((B * B * (r : ℤ) : ℤ) : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    push_cast
    ring
  have ha : (A : ℝ)^2 = ((A * A : ℤ) : ℝ) := by simp [pow_two]
  have he (heq : A*A = B*B*(r : ℤ)) :
      (A : ℝ)^2 = ((B : ℝ) * √(r : ℝ))^2 := by rw [ha,hs,heq]
  have hp (hlt : B*B*(r : ℤ) < A*A) :
      ((B : ℝ) * √(r : ℝ))^2 < (A : ℝ)^2 := by rw [ha,hs]; exact_mod_cast hlt
  have hn (hlt : A*A < B*B*(r : ℤ)) :
      (A : ℝ)^2 < ((B : ℝ) * √(r : ℝ))^2 := by rw [ha,hs]; exact_mod_cast hlt
  unfold signTest at h
  dsimp only at h
  split at h
  next hB =>
    have hb : (B : ℝ) * √(r : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hB.le) (Real.sqrt_nonneg _)
    split at h
    · contradiction
    next hA =>
      have h0 : 0 ≤ (A : ℝ) := by exact_mod_cast le_of_not_gt (not_or.mp hA).1
      split at h
      next eq =>
        left
        refine ⟨(Option.some.inj h).symm, ?_⟩
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (he eq) with e | e <;> linarith
      next ne =>
        right
        refine ⟨(Option.some.inj h).symm, ?_⟩
        have lt := hp (lt_of_le_of_ne (le_of_not_gt (not_or.mp hA).2) (Ne.symm ne))
        by_contra! hh
        nlinarith
  next hB =>
    have hb : 0 ≤ (B : ℝ) * √(r : ℝ) :=
      mul_nonneg (by exact_mod_cast le_of_not_gt hB) (Real.sqrt_nonneg _)
    split at h
    next hA =>
      right
      exact ⟨(Option.some.inj h).symm, add_pos_of_pos_of_nonneg (by exact_mod_cast hA) hb⟩
    next hA =>
      have h0 : (A : ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt hA
      split at h
      · contradiction
      next hle =>
        split at h
        next eq =>
          left
          refine ⟨(Option.some.inj h).symm, ?_⟩
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp (he eq) with e | e <;> linarith
        next ne =>
          right
          refine ⟨(Option.some.inj h).symm, ?_⟩
          have lt := hn (lt_of_le_of_ne (le_of_not_gt hle) ne)
          by_contra! hh
          nlinarith

theorem pair_spec {c : Data} (hd : 0 < c.den) {x y : Row} {k : ℕ}
    (h : pair c x y = some k) :
    1 ≤ dist (point c x) (point c y) ∧
    k = if dist (point c x) (point c y) = 1 then 1 else 0 := by
  classical
  unfold pair at h
  dsimp only at h
  cases hh : sq (c.roots.headD 0) c.roots x y with
  | none => rw [hh] at h; contradiction
  | some p =>
    obtain ⟨A,B⟩ := p
    rw [hh] at h
    have hn : 0 < (c.den : ℝ) := by exact_mod_cast hd
    have he : dist (point c x) (point c y) ^ 2 =
        ((A : ℝ) + B * √(c.roots.headD 0 : ℝ)) / (c.den : ℝ)^2 := by
      rw [EuclideanSpace.dist_sq_eq,
        ← sq_spec _ _ _ _ _ _ hh, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      change dist (coord c.roots x i / c.den) (coord c.roots y i / c.den) ^ 2 = _
      rw [Real.dist_eq, sq_abs, ← sub_div, div_pow]
    have hg : (dist (point c x) (point c y)^2 - 1) * (c.den : ℝ)^2 =
        ((A - (c.den : ℤ) * c.den : ℤ) : ℝ) + B * √(c.roots.headD 0 : ℝ) := by
      rw [he]
      push_cast
      field_simp
      ring
    have hd0 := dist_nonneg (x := point c x) (y := point c y)
    rcases sign_spec h with ⟨rfl,hz⟩ | ⟨rfl,hp⟩
    · have hz' := (mul_eq_zero.mp (hg.trans hz)).resolve_right (by positivity)
      have e : dist (point c x) (point c y) = 1 := by nlinarith
      simp [e]
    · have h' := pos_of_mul_pos_left (hg.symm ▸ hp : 0 <
          (dist (point c x) (point c y)^2 - 1) * (c.den : ℝ)^2) (sq_nonneg _)
      have e : 1 < dist (point c x) (point c y) := by nlinarith
      simp [e.le, ne_of_gt e]

end
end ContactProofs.Values.Cert
