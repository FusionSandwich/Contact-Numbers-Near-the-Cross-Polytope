/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Next.Reflection

/-! # Eleven §5, equality in the rank-three bound

The four sites and their two anchors have an affine dependence. After
eliminating both anchor coefficients the diagonal of the four equations
is three. Equality in diagonal dominance is a sum of six nonnegative
two-variable quadratic forms. -/

namespace ContactProofs.Next
noncomputable section

def Short (x y : E 4) : Prop := 1 ≤ sqd x y ∧ sqd x y ≤ 2

private def loss (p u v : ℝ) := (2-p)*(u+v)^2 + (p-1)*(u-v)^2

private theorem loss_pos {p : ℝ} (h : 1 ≤ p ∧ p ≤ 2) (u v : ℝ) :
    0 ≤ loss p u v :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr h.2) (sq_nonneg _))
    (mul_nonneg (sub_nonneg.mpr h.1) (sq_nonneg _))

private theorem loss_eq {p u v : ℝ} (h : 1 ≤ p ∧ p ≤ 2) (he : loss p u v = 0) :
    (p = 1 ∧ u = -v) ∨ (p = 2 ∧ u = v) ∨ (u = 0 ∧ v = 0) := by
  have h₁ := mul_nonneg (sub_nonneg.mpr h.2) (sq_nonneg (u+v))
  have h₂ := mul_nonneg (sub_nonneg.mpr h.1) (sq_nonneg (u-v))
  unfold loss at he
  have e₁ : (2-p)*(u+v)^2 = 0 := by linarith
  have e₂ : (p-1)*(u-v)^2 = 0 := by linarith
  rcases mul_eq_zero.mp e₁ with e | e
  · rcases mul_eq_zero.mp e₂ with e' | e'
    · linarith
    · exact .inr (.inl ⟨by linarith,by nlinarith⟩)
  · rcases mul_eq_zero.mp e₂ with e' | e'
    · exact .inl ⟨by linarith,by nlinarith⟩
    · have ha : u+v = 0 := by nlinarith
      have hb : u-v = 0 := by nlinarith
      exact .inr (.inr ⟨by linarith,by linarith⟩)

variable {a b u v w t : E 4}

/-- Four short sites touching both ends of a unit segment. -/
structure Link (a b u v w t : E 4) : Prop where
  ab : sqd a b = 1
  ua : sqd u a = 1
  ub : sqd u b = 1
  va : sqd v a = 1
  vb : sqd v b = 1
  wa : sqd w a = 1
  wb : sqd w b = 1
  ta : sqd t a = 1
  tb : sqd t b = 1
  uv : Short u v
  uw : Short u w
  ut : Short u t
  vw : Short v w
  vt : Short v t
  wt : Short w t

set_option maxHeartbeats 700000 in
private theorem Link.losses (h : Link a b u v w t) :
    ∃ U V W T : ℝ, (U ≠ 0 ∨ V ≠ 0 ∨ W ≠ 0 ∨ T ≠ 0) ∧
      loss (sqd u v) U V + loss (sqd u w) U W + loss (sqd u t) U T +
        loss (sqd v w) V W + loss (sqd v t) V T + loss (sqd w t) W T = 0 := by
  obtain ⟨A,B,U,V,W,T,k,hs,hne,hr⟩ := six_rows a b u v w t
  have ea := hr a
  have eb := hr b
  have eu := hr u
  have ev := hr v
  have ew := hr w
  have et := hr t
  rw [sqd_self,h.ab,sqd_comm a u,h.ua,sqd_comm a v,h.va,sqd_comm a w,h.wa,
    sqd_comm a t,h.ta] at ea
  rw [sqd_comm b a,h.ab,sqd_self,sqd_comm b u,h.ub,sqd_comm b v,h.vb,sqd_comm b w,h.wb,
    sqd_comm b t,h.tb] at eb
  rw [h.ua,h.ub,sqd_self] at eu
  rw [h.va,h.vb,sqd_comm v u,sqd_self] at ev
  rw [h.wa,h.wb,sqd_comm w u,sqd_comm w v,sqd_self] at ew
  rw [h.ta,h.tb,sqd_comm t u,sqd_comm t v,sqd_comm t w,sqd_self] at et
  have eA : A = k := by linarith only [ea]
  have eB : B = k := by linarith only [eb]
  subst A
  subst B
  refine ⟨U,V,W,T,?_,?_⟩
  · by_contra! hn
    have hk : k = 0 := by rcases hn with ⟨hu,hv,hw,ht⟩; linarith
    simp [hk,hn.1,hn.2.1,hn.2.2.1,hn.2.2.2] at hne
  · unfold loss
    linear_combination 2 * U * eu + 2 * V * ev + 2 * W * ew + 2 * T * et +
      (U+V+W+T) * hs

/-- The two distances from a triangle of contacts force the third
squared distance to be two. Every distance is one or squared length two. -/
theorem Link.rigid (h : Link a b u v w t) :
    (sqd u v = 1 ∨ sqd u v = 2) ∧
    (sqd u w = 1 → sqd v w = 1 → sqd u v = 2) ∧
    (sqd u w ≠ 1 → sqd v w ≠ 1 → sqd u v = 2) := by
  obtain ⟨U,V,W,T,hn,he⟩ := h.losses
  have h1 := loss_pos h.uv U V
  have h2 := loss_pos h.uw U W
  have h3 := loss_pos h.ut U T
  have h4 := loss_pos h.vw V W
  have h5 := loss_pos h.vt V T
  have h6 := loss_pos h.wt W T
  have hu := loss_eq h.uv (show loss (sqd u v) U V = 0 by linarith)
  have hw := loss_eq h.uw (show loss (sqd u w) U W = 0 by linarith)
  have ht := loss_eq h.ut (show loss (sqd u t) U T = 0 by linarith)
  have hv := loss_eq h.vw (show loss (sqd v w) V W = 0 by linarith)
  have hne : U ≠ 0 := by
    intro hz
    have vz : V = 0 := by rcases hu with h | h | h <;> linarith
    have wz : W = 0 := by rcases hw with h | h | h <;> linarith
    have tz : T = 0 := by rcases ht with h | h | h <;> linarith
    simp [hz,vz,wz,tz] at hn
  rcases hu with ⟨hu,hs⟩ | ⟨hu,_⟩ | ⟨hu,_⟩
  · refine ⟨Or.inl hu, fun ha hb => ?_, fun ha hb => ?_⟩
    · exfalso
      apply hne
      rcases hw with h | h | h <;> rcases hv with g | g | g <;> linarith
    · exfalso
      apply hne
      rcases hw.resolve_left (fun e => ha e.1) with h | h <;>
        rcases hv.resolve_left (fun e => hb e.1) with g | g <;> linarith
  · exact ⟨Or.inr hu, fun _ _ => hu, fun _ _ => hu⟩
  · exact (hne hu).elim

#print axioms Link.rigid
end
end ContactProofs.Next
