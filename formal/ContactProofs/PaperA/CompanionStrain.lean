/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.PointStrain

/-! # The normal of the pole rows at a companion

Section `sec:explicit`: the row from a companion to a touching cap has a component of length
`(√(d+1) - 2 c h)/√d` normal to the pole rows. -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ}

abbrev Free (e : Fin d) := {i : Fin d // i ≠ e}

theorem free_card (e : Fin d) : Fintype.card (Free e) + 1 = d := by
  have h := Fintype.card_subtype_compl (fun i : Fin d => i = e)
  rw [Fintype.card_subtype_eq,Fintype.card_fin] at h
  have := e.pos
  change Fintype.card {i : Fin d // ¬ i = e} + 1 = d
  omega

/-- Rows from the companion to the poles, in the scale `√2`. -/
def poleRow (e : Fin d) (k : ℕ) (i : Free e) : E d := Real.sqrt 2 • (hybrid e k - axis i.1)

theorem poleRow_gram (hd : 2 ≤ d) {k : ℕ} (hk : threshold d - 1 < k ∧ (k:ℝ) < threshold d)
    (e : Fin d) (i j : Free e) : ⟪poleRow e k i, poleRow e k j⟫ = 1 + if i = j then 1 else 0 := by
  have hi := ((hybrid_incidence hd hk e i.1).2.2).mpr i.2
  have hj := ((hybrid_incidence hd hk e j.1).2.2).mpr j.2
  rw [poleRow,poleRow,real_inner_smul_left,real_inner_smul_right,← mul_assoc,root2_sq]
  have h1 := norm_sub_sq_real (hybrid e k - axis i.1) (hybrid e k - axis j.1)
  rw [← dist_eq_norm (hybrid e k),← dist_eq_norm (hybrid e k),hi,hj,sub_sub_sub_cancel_left] at h1
  have h2 : ‖axis j.1 - axis i.1‖^2 = if i = j then 0 else 1 := by
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg h,← dist_eq_norm]
      have : dist (vertex (j.1,true)) (vertex (i.1,true)) = 1 :=
        (vertex_contact _ _ _ _).mpr fun h' => h (Subtype.ext h')
      rw [show axis j.1 = vertex (j.1,true) from rfl,show axis i.1 = vertex (i.1,true) from rfl,this]
      norm_num
  rw [h2] at h1
  split_ifs at h1 ⊢ <;> linarith

/-- The row to a touching cap, in the scale `√2`. -/
def capRow (e : Fin d) (s : Finset (Fin d)) : E d := Real.sqrt 2 • (hybrid e s.card - cap s)

theorem capRow_pole (hd : 2 ≤ d) (e : Fin d) (s : Finset (Fin d)) (he : e ∉ s)
    (hk : threshold d - 1 < s.card ∧ (s.card:ℝ) < threshold d) (i : Free e) :
    ⟪capRow e s, poleRow e s.card i⟫ = 1 - if i.1 ∈ s then 2*capUnit d else 0 := by
  have hi := ((hybrid_incidence hd hk e i.1).2.2).mpr i.2
  have hc := hybrid_contact hd e s he
  rw [capRow,poleRow,real_inner_smul_left,real_inner_smul_right,← mul_assoc,root2_sq]
  have h1 := norm_sub_sq_real (hybrid e s.card - cap s) (hybrid e s.card - axis i.1)
  rw [← dist_eq_norm (hybrid e s.card),← dist_eq_norm (hybrid e s.card),hi,hc,
    sub_sub_sub_cancel_left,← dist_eq_norm,dist_comm,(cap_axis (by omega) s i.1).1] at h1
  split_ifs at h1 ⊢ <;> linarith

theorem capRow_norm (hd : 2 ≤ d) (e : Fin d) (s : Finset (Fin d)) (he : e ∉ s) :
    ‖capRow e s‖^2 = 2 := by
  have hc := hybrid_contact hd e s he
  rw [capRow,norm_smul,← dist_eq_norm,hc,mul_one,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (by norm_num)]

/-- The normal part of the cap row. -/
theorem companion_normal (hd : 2 ≤ d) (e : Fin d) (s : Finset (Fin d)) (he : e ∉ s)
    (hk : threshold d - 1 < s.card ∧ (s.card:ℝ) < threshold d) :
    ∃ (γ : Free e → ℝ) (N : E d), N = capRow e s - ∑ i, γ i • poleRow e s.card i ∧
      (∀ i, ⟪poleRow e s.card i, N⟫ = 0) ∧ ∑ i, γ i^2 ≤ 1/d + 2 ∧
      ‖N‖^2 = (capRoot d - 2*capUnit d*s.card)^2/d ∧
      1 ≤ capRoot d - 2*capUnit d*s.card ∧ capRoot d - 2*capUnit d*s.card < 1 + 2*capUnit d := by
  have hd1 : 1 ≤ d := by omega
  have hdR : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hr := root_gt_one hd1
  have hq := root_sq d
  set r := capRoot d
  set c := capUnit d with hc
  have hc0 : 0 < c := unit_pos hd1
  have hcr : c*(r-1) = 1 := inv_mul_cancel₀ (by linarith)
  set h : ℝ := (s.card : ℝ) with hh
  have hM : threshold d = (r-1)^2/2 := rfl
  have hk0 := hk
  rw [hM] at hk
  have hch : 2*c*((r-1)^2/2) = r - 1 := by linear_combination (r-1)*hcr
  have w1 : 1 ≤ r - 2*c*h := by nlinarith [mul_lt_mul_of_pos_left hk.2 hc0]
  have w2 : r - 2*c*h < 1 + 2*c := by nlinarith [mul_lt_mul_of_pos_left hk.1 hc0]
  let g : Free e → ℝ := fun i => 1 - if i.1 ∈ s then 2*c else 0
  have hg (i) : ⟪capRow e s, poleRow e s.card i⟫ = g i := capRow_pole hd e s he hk0 i
  have hn : (Fintype.card (Free e) : ℝ) = d - 1 := by
    have := free_card e
    have : (Fintype.card (Free e) : ℝ) + 1 = d := by exact_mod_cast this
    linarith
  have hsum (a : ℝ) : ∑ i : Free e, (if i.1 ∈ s then a else 0) = h*a := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    congr 1
    rw [hh]
    norm_cast
    refine card_bij (fun i _ => i.1) (fun i hi => (mem_filter.mp hi).2)
      (fun _ _ _ _ h => Subtype.ext h) fun i hi => ⟨⟨i,fun h => he (h ▸ hi)⟩,?_,rfl⟩
    simp [hi]
  have g1 : ∑ i, g i = d - 1 - 2*c*h := by
    simp only [g,sum_sub_distrib,hsum,sum_const,card_univ,nsmul_eq_mul,hn]; ring
  have g2 : ∑ i, g i^2 = d - 1 - 4*c*h + 4*c^2*h := by
    have : ∀ i, g i^2 = 1 - if i.1 ∈ s then 4*c - 4*c^2 else 0 := by
      intro i; simp only [g]; split_ifs <;> ring
    simp only [this,sum_sub_distrib,hsum,sum_const,card_univ,nsmul_eq_mul,hn]; ring
  obtain ⟨G,hG⟩ : ∃ G, G = ∑ i, g i := ⟨_,rfl⟩
  rw [← hG] at g1
  let γ : Free e → ℝ := fun i => g i - G/d
  have γ1 : ∑ i, γ i = G/d := by
    simp only [γ,sum_sub_distrib,← hG,sum_const,card_univ,nsmul_eq_mul,hn]; field_simp; ring
  let N := capRow e s - ∑ i, γ i • poleRow e s.card i
  have hN (i) : ⟪poleRow e s.card i, N⟫ = 0 := by
    have a1 : ⟪poleRow e s.card i, ∑ j, γ j • poleRow e s.card j⟫ = G/d + γ i := by
      rw [inner_sum,← γ1]
      have a0 : ∀ j, ⟪poleRow e s.card i, γ j • poleRow e s.card j⟫ =
          γ j + if i = j then γ j else 0 := fun j => by
        rw [inner_smul_right,poleRow_gram hd hk0]; split_ifs <;> ring
      rw [sum_congr rfl fun j _ => a0 j,sum_add_distrib,sum_ite_eq,if_pos (mem_univ _)]
    rw [inner_sub_right,a1,real_inner_comm,hg]
    simp only [γ]; ring
  have hd2 : (d:ℝ) = r^2 - 1 := by linarith
  refine ⟨γ,N,rfl,hN,?_,?_,w1,w2⟩
  · have e1 : ∑ i, γ i^2 = ∑ i, g i^2 - (d+1)*(G/d)^2 := by
      have : ∀ i, γ i^2 = g i^2 - 2*(G/d)*g i + (G/d)^2 := fun i => by
        change (g i - G/d)^2 = _; ring
      rw [sum_congr rfl fun i _ => this i,sum_add_distrib,sum_sub_distrib,← mul_sum,← hG,sum_const,
        card_univ,nsmul_eq_mul,hn]
      field_simp; ring
    have e2 : c^2*h ≤ 1/2 := by
      have h1 := mul_le_mul_of_nonneg_left hk.2.le (sq_nonneg c)
      have : c^2*((r-1)^2/2) = 1/2 := by linear_combination (c*(r-1)+1)/2*hcr
      linarith
    have e3 : ∑ i, g i^2 - (d+1)*(G/d)^2 =
        1/d - 4*c^2*h^2/d + 4*c^2*h - ((1+2*c*h)/d)^2 := by
      rw [g1,g2]; field_simp; ring
    rw [e1,e3]
    have e4 : 0 ≤ 4*c^2*h^2/d := div_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg c)) (sq_nonneg h)) hdR.le
    linarith [sq_nonneg ((1+2*c*h)/(d:ℝ))]
  · have e1 : ‖N‖^2 = 2 - ∑ i, γ i * g i := by
      have a1 : ⟪N, N⟫ = ⟪capRow e s, N⟫ - ⟪∑ i, γ i • poleRow e s.card i, N⟫ := by
        rw [← inner_sub_left]
      have a2 : ⟪∑ i, γ i • poleRow e s.card i, N⟫ = 0 := by
        rw [sum_inner]
        exact sum_eq_zero fun i _ => by rw [real_inner_smul_left,hN,mul_zero]
      have a3 : ⟪capRow e s, N⟫ = 2 - ∑ i, γ i * g i := by
        change ⟪capRow e s, capRow e s - ∑ i, γ i • poleRow e s.card i⟫ = _
        rw [inner_sub_right,real_inner_self_eq_norm_sq,capRow_norm hd e s he,inner_sum]
        exact congrArg _ (sum_congr rfl fun i _ => by rw [inner_smul_right,hg])
      rw [← real_inner_self_eq_norm_sq,a1,a2,a3,sub_zero]
    have e2 : ∑ i, γ i * g i = ∑ i, g i^2 - G^2/d := by
      have : ∀ i, γ i * g i = g i^2 - (G/d)*g i := fun i => by simp only [γ]; ring
      simp only [this,sum_sub_distrib,← mul_sum,← hG]
      ring
    rw [e1,e2,g1,g2]
    have e5 : c*d = r+1 := by rw [hd2]; linear_combination (r+1)*hcr
    field_simp
    linear_combination -4*h*c*e5 - hq

/-- The velocity of a companion. -/
theorem companion_velocity (hd : 5 ≤ d) (e : Fin d) (s : Finset (Fin d)) (he : e ∉ s)
    (hk : threshold d - 1 < s.card ∧ (s.card:ℝ) < threshold d) {X : Finset (E d)} {S : ℝ}
    (hx : hybrid e s.card ∈ X) (hs : cap s ∈ X) (hc : cross d ⊆ X) (u : E d → E d)
    (hS : strain X u ≤ S) (hu : 2 * ∑ y ∈ cross d, ‖u y‖^2 ≤ S) :
    ‖u (hybrid e s.card)‖^2 ≤ 81*d*S := by
  have hd2 : 2 ≤ d := by omega
  have hdR : (5:ℝ) ≤ d := by exact_mod_cast hd
  have hS0 : 0 ≤ S := (strain_nonneg X u).trans hS
  have r2 : Real.sqrt 2^2 = 2 := Real.sq_sqrt (by norm_num)
  set x := hybrid e s.card with hxd
  set w := u x
  obtain ⟨γ,N,hN,h1,h2,h3,h4,-⟩ := companion_normal hd2 e s he hk
  -- the pole rows
  have f1 : ∑ i, ⟪poleRow e s.card i, w⟫^2 ≤ 4*S := by
    have h := pole_rows (T := (univ : Finset (Free e)).image fun i => axis i.1) hx hc
      (fun y hy => by obtain ⟨i,-,rfl⟩ := mem_image.mp hy; exact mem_cross.mpr ⟨i.1,Or.inl rfl⟩)
      (fun y hy => by
        obtain ⟨i,-,rfl⟩ := mem_image.mp hy
        exact ((hybrid_incidence hd2 hk e i.1).2.2).mpr i.2) u hS hu
    have hinj : Function.Injective fun i : Free e => axis i.1 := fun a b h => Subtype.ext
      (Prod.mk.inj (vertex_injective d (a₁ := (a.1,true)) (a₂ := (b.1,true)) h)).1
    rw [sum_image fun a _ b _ h => hinj h] at h
    refine le_trans (le_of_eq ?_) h
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [poleRow,real_inner_smul_left,mul_pow,r2]
  -- the cap row
  have f2 : ⟪capRow e s, w⟫^2 ≤ 18*S := by
    have a1 := (strain_star hx (singleton_subset_iff.mpr hs)
      (by simpa using hybrid_contact hd2 e s he) u).trans hS
    rw [sum_singleton] at a1
    have a2 := cap_velocity (by omega) s hs hc u hS hu
    have a3 := abs_real_inner_le_norm (x - cap s) (u (cap s))
    rw [← dist_eq_norm,hybrid_contact hd2 e s he,one_mul] at a3
    have a4 := pow_le_pow_left₀ (abs_nonneg _) a3 2
    rw [sq_abs] at a4
    rw [capRow,real_inner_smul_left,mul_pow,r2]
    have a5 : ⟪x - cap s, w⟫ = ⟪x - cap s, u x - u (cap s)⟫ + ⟪x - cap s, u (cap s)⟫ := by
      rw [← inner_add_right,sub_add_cancel]
    rw [a5]
    nlinarith [sq_nonneg (2*⟪x - cap s, u x - u (cap s)⟫ - ⟪x - cap s, u (cap s)⟫)]
  have hdp : (0:ℝ) < d := by linarith
  have hNp : 1/d ≤ ‖N‖^2 := by
    rw [h3]
    exact div_le_div_of_nonneg_right (one_le_pow₀ h4) hdp.le
  have hN0 : N ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hNp
    have : 0 < 1/(d:ℝ) := by positivity
    linarith [show (0:ℝ)^2 = 0 by norm_num]
  -- the normal component
  have f3 : ⟪N, w⟫^2 ≤ 58*S := by
    have a1 : ⟪N, w⟫ = ⟪capRow e s, w⟫ - ∑ i, γ i * ⟪poleRow e s.card i, w⟫ := by
      rw [hN,inner_sub_left,sum_inner]
      simp only [real_inner_smul_left]
    have a2 := sum_mul_sq_le_sq_mul_sq univ γ fun i => ⟪poleRow e s.card i, w⟫
    have a3 : ∑ i, γ i^2 ≤ 11/5 := h2.trans (by
      have : 1/(d:ℝ) ≤ 1/5 := one_div_le_one_div_of_le (by norm_num) hdR
      linarith)
    have a4 : (∑ i, γ i * ⟪poleRow e s.card i, w⟫)^2 ≤ 11/5*(4*S) :=
      a2.trans (mul_le_mul a3 f1 (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num))
    rw [a1]
    nlinarith [sq_nonneg (⟪capRow e s, w⟫ + ∑ i, γ i * ⟪poleRow e s.card i, w⟫)]
  let t := ⟪N, w⟫/‖N‖^2
  have hnp : 0 < ‖N‖^2 := lt_of_lt_of_le (by positivity) hNp
  have b1 : ⟪N, w - t • N⟫ = 0 := by
    rw [inner_sub_right,inner_smul_right,real_inner_self_eq_norm_sq]
    simp only [t]; field_simp; ring
  have b2 := gram_span _ (free_card e)
    (fun i j => by rw [poleRow_gram hd2 hk e]; congr) hN0 h1 b1
  have b3 : ∑ i, ⟪poleRow e s.card i, w - t • N⟫^2 = ∑ i, ⟪poleRow e s.card i, w⟫^2 :=
    sum_congr rfl fun i _ => by rw [inner_sub_right,inner_smul_right,h1,mul_zero,sub_zero]
  have b4 : ‖w‖^2 = ‖w - t • N‖^2 + ⟪N, w⟫^2/‖N‖^2 := by
    have a1 := norm_add_sq_real (w - t • N) (t • N)
    rw [sub_add_cancel,inner_smul_right,real_inner_comm,b1,norm_smul,mul_pow,Real.norm_eq_abs,
      sq_abs] at a1
    rw [a1]; simp only [t]; field_simp; ring
  have b5 : ⟪N, w⟫^2/‖N‖^2 ≤ d*(58*S) := by
    rw [div_le_iff₀ hnp]
    have : 1 ≤ d*‖N‖^2 := by
      have := mul_le_mul_of_nonneg_left hNp hdp.le
      rwa [mul_one_div_cancel hdp.ne'] at this
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 58*S)]
  rw [b4]
  rw [b3] at b2
  nlinarith [mul_le_mul_of_nonneg_right hdR hS0]

#print axioms companion_velocity
end ContactProofs.PaperA
