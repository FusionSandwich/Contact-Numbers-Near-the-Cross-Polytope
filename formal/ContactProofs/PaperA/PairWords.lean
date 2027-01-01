/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.PairFrame

/-! # Constant length and the four sign triples in Theorem `th:contain` -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA.PairFrame

open TripleSign
variable {d : ℕ} {Z O : Finset (E d)} {c x y a : E d} (F : PairFrame Z)
variable (H : SectionData Z O c)
include H

theorem product (hx : x ∈ O) (hy : y ∈ O) :
    ⟪ray c x,ray c y⟫ = ‖F.residual c x‖^2 +
      (value (F.word c x).1 * value (F.word c y).1 +
       value (F.word c x).2.1 * value (F.word c y).2.1 +
       value (F.word c x).2.2 * value (F.word c y).2.2) := by
  obtain ⟨hi,hj,hk⟩ := F.normal H hx
  obtain ⟨hi',hj',hk'⟩ := F.coords H hy
  have he : ⟪F.residual c x,ray c y⟫ = ‖F.residual c x‖^2 := by
    have e := congrArg (fun u : E d => ⟪F.residual c x,u⟫) (F.common H hx hy)
    change ⟪F.residual c x,F.residual c x⟫ =
      ⟪F.residual c x,ray c y - F.sumSigns c (F.word c y)⟫ at e
    rw [real_inner_self_eq_norm_sq] at e
    simpa only [sumSigns,inner_sub_right,inner_add_right,real_inner_smul_right,
      hi,hj,hk,mul_zero,add_zero,sub_zero] using e.symm
  change ⟪ray c x - F.sumSigns c (F.word c x),ray c y⟫ = _ at he
  rw [inner_sub_left, sumSigns, inner_add_left, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_comm (ray c y) (radial c F.i),
    real_inner_comm (ray c y) (radial c F.j), real_inner_comm (ray c y) (radial c F.k),
    ← hi', ← hj', ← hk'] at he
  exact sub_eq_iff_eq_add.mp he

theorem length (hx : x ∈ O) : ‖ray c x‖^2 = ‖F.residual c x‖^2 + 3 := by
  rw [← real_inner_self_eq_norm_sq, F.product H hx hx, ← sq, ← sq, ← sq,
    square,square,square]
  norm_num

theorem diff (hx : x ∈ O) (hy : y ∈ O) :
    ‖ray c x - ray c y‖^2 = 4 * (flips (F.word c x) (F.word c y) : ℝ) := by
  rw [norm_sub_sq_real,F.length H hx,F.length H hy,F.product H hx hy,
    ← F.common H hx hy, ← TripleSign.distance]
  have hs (s t : TripleSign) :
      6 - 2 * (value s.1 * value t.1 + value s.2.1 * value t.2.1 +
        value s.2.2 * value t.2.2) =
      (value s.1 - value t.1)^2 + (value s.2.1 - value t.2.1)^2 +
        (value s.2.2 - value t.2.2)^2 := by
    linarith only [square s.1,square s.2.1,square s.2.2,square t.1,square t.2.1,square t.2.2]
  linarith only [hs (F.word c x) (F.word c y)]

theorem fixed (ha : a ∈ O) (hx : x ∈ O) (hy : y ∈ O) (hne : x ≠ y) :
    4 * (flips (F.word c x) (F.word c y) : ℝ) * excess c a ^ 2 = 2 := by
  have he (z : E d) (hz : z ∈ O) : ‖ray c z‖^2 = ‖ray c a‖^2 := by
    rw [F.length H hz,F.length H ha,F.common H hz ha]
  rw [← same_excess (H.pos x hx) (H.pos a ha) (he x hx)]
  exact (repeated_signs (H.pos x hx) (H.pos y hy) ((he x hx).trans (he y hy).symm)
    (H.touch x hx y hy hne) (F.diff H hx hy)).1

/-- The sign triples are the four even words. In particular d = 5,
the common height is 1/2 and the residual vector has squared norm 5. -/
theorem classify (ha : a ∈ O) (h0 : F.word c a = origin) :
    d = 5 ∧ O.image (F.word c) = even ∧ (∀ x ∈ O, excess c x = 1/2) ∧
      ‖F.residual c a‖^2 = 5 := by
  have dim := H.dim
  have ho := H.outside
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp (show 1 < O.card by omega)
  let k := flips (F.word c x) (F.word c y)
  have he : 4 * (k : ℝ) * excess c a ^ 2 = 2 := F.fixed H ha hx hy hne
  have hk : 0 < k := Nat.pos_of_ne_zero (by
    intro h
    rw [h,Nat.cast_zero,mul_zero,zero_mul] at he
    norm_num at he)
  have hd (u : E d) (hu : u ∈ O) (v : E d) (hv : v ∈ O) (hne : u ≠ v) :
      flips (F.word c u) (F.word c v) = k := by
    have ht := (F.fixed H ha hu hv hne).trans he.symm
    have hh := mul_right_cancel₀ (pow_ne_zero 2 (H.pos a ha).ne') ht
    exact_mod_cast (mul_left_cancel₀ (by norm_num : (4 : ℝ) ≠ 0) hh)
  obtain ⟨h2,h4,hev⟩ := code ha (by omega) (F.word c) h0 hk hd
  rw [h2] at he
  have ht : excess c a = 1/2 := by norm_num at he; nlinarith [H.pos a ha]
  refine ⟨by omega,hev,?_,?_⟩
  · intro v hv
    have hl : ‖ray c v‖^2 = ‖ray c a‖^2 := by
      rw [F.length H hv,F.length H ha,F.common H hv ha]
    exact (same_excess (H.pos v hv) (H.pos a ha) hl).trans ht
  · have hr := ray_length (H.pos a ha)
    rw [ht,F.length H ha] at hr
    linarith

#print axioms classify
end ContactProofs.PaperA.PairFrame
