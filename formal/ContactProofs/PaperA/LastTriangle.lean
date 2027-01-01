/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.LastWords

/-! # Scale and inner products forced by the three touching points -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

open scoped RealInnerProductSpace
open TripleSign
variable {d : ℕ} {X : Finset (E d)} {F : FinalStage X} {x y : E d}
namespace LastAxes
variable (G : LastAxes F)

/-- The three surviving words are equidistant and have length-three
Hamming distance two. This fixes their height and residual norm. -/
theorem triangle_data :
    (∀ x ∈ F.Remainder, excess F.c x = 1/2) ∧
    (∀ x ∈ F.O, ‖G.rem x‖^2 = 5) ∧
    ∀ x ∈ F.Remainder, ∀ y ∈ F.Remainder, x ≠ y → ⟪G.proj x,G.proj y⟫ = -1 := by
  have hn : F.Remainder.card = 3 := F.level_three.2
  obtain ⟨a,ha,b,hb,t,ht,hab,hat,hbt⟩ := two_lt_card.mp (show 2 < F.Remainder.card by omega)
  have he := G.uniform ha ha hb hab
  have hk : 0 < flips (G.signs a) (G.signs b) := by
    by_contra! h0
    rw [show flips (G.signs a) (G.signs b) = 0 by omega] at he
    norm_num at he
  have hp := F.pos (F.rem_sub ha)
  have hf (u) (hu : u ∈ F.Remainder) (v) (hv : v ∈ F.Remainder) (hne : u ≠ v) :
      flips (G.signs a) (G.signs b) = flips (G.signs u) (G.signs v) := by
    have hh := mul_right_cancel₀ (pow_ne_zero 2 hp.ne') (he.trans (G.uniform ha hu hv hne).symm)
    exact_mod_cast (mul_left_cancel₀ (by norm_num : (4:ℝ) ≠ 0) hh)
  have h₂ := TripleSign.triangle _ _ _ hk (hf _ ha _ ht hat) (hf _ hb _ ht hbt)
  rw [h₂] at he
  have hhalf : excess F.c a = 1/2 := by norm_num at he; nlinarith
  refine ⟨fun u hu => (same_excess (F.pos (F.rem_sub hu)) hp (G.norm_same hu ha)).trans hhalf,
    ?_,?_⟩
  · intro u hu
    have hl := ray_length hp
    rw [hhalf,G.norm_ray (F.rem_sub ha),G.norm_proj ha] at hl
    rw [G.common hu (F.rem_sub ha)]
    linarith
  · intro u hu v hv hne
    rw [G.sign_dot hu hv,← hf _ hu _ hv hne,h₂]
    norm_num

include G in
theorem half_le (hx : x ∈ F.O) : 1/2 ≤ excess F.c x := by
  have hp := F.pos hx
  have hl : ‖ray F.c x‖^2 ≤ 8 := by
    rw [G.norm_ray hx,G.triangle_data.2.1 x hx]
    linarith only [G.bound hx]
  have hh := mul_le_mul_of_nonneg_right hl (sq_nonneg (excess F.c x))
  rw [ray_length hp] at hh
  by_contra! hn
  nlinarith only [hh,mul_neg_of_neg_of_pos (sub_neg.mpr hn)
    (show 0 < 4*excess F.c x + 1 by positivity)]

end LastAxes

theorem exterior_dot_le {c : E d} (hx : 1/2 ≤ excess c x) (hy : 1/2 ≤ excess c y)
    (hs : 1 ≤ dist x y) : ⟪ray c x,ray c y⟫ ≤ 4 := by
  have hp : 0 < excess c x := by linarith
  have hq : 0 < excess c y := by linarith
  have hh : excess c x * excess c y * ⟪ray c x,ray c y⟫ ≤ excess c x + excess c y := by
    have h := norm_sub_sq_real (x-c) (y-c)
    rw [sub_sub_sub_cancel_right,← dist_eq_norm,← dist_eq_norm,← dist_eq_norm] at h
    rw [mul_assoc,← real_inner_smul_right,← real_inner_smul_left,
      ray_scale hp,ray_scale hq,real_inner_smul_left,real_inner_smul_right,
      ← mul_assoc,← sq,Real.sq_sqrt (by norm_num)]
    unfold excess
    linarith only [h,(sep_sq x y).mp hs]
  apply le_of_mul_le_mul_left _ (mul_pos hp hq)
  exact hh.trans (by linarith only [mul_le_mul_of_nonneg_left hx hq.le,
    mul_le_mul_of_nonneg_left hy hp.le])

theorem LastAxes.proj_le (G : LastAxes F) (hx : x ∈ F.O) (hy : y ∈ F.O) (hn : x ≠ y) :
    ⟪G.proj x,G.proj y⟫ ≤ -1 := by
  have h := exterior_dot_le (G.half_le hx) (G.half_le hy)
    (F.sep (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 hn)
  rw [G.split_inner hx hy,G.triangle_data.2.1 x hx] at h
  linarith

#print axioms LastAxes.triangle_data
#print axioms LastAxes.proj_le

end ContactProofs.PaperA
