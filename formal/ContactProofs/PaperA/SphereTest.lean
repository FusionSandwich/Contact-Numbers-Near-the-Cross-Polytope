/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.AffineTest

/-! # The rank test for points on a sphere

Points at distance one from every vertex of a unit simplex with `z` vertices lie on a sphere in a
space of dimension `d-z+1`. The center in the test is any point on the line through the center of
that sphere and the mean of the points. -/

open Classical Matrix Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {ι : Type*} [Fintype ι] {T : Matrix ι ι ℝ} {x : ι → E d}

theorem sphere_test (hT : ∀ i j, T i j = 1 - dist (x i) (x j) ^ 2) (Z : Finset (E d)) {n z f : ℕ}
    (hn : Fintype.card ι = n) (hz : Z.card = z)
    (hn0 : 0 < n) (hz0 : 0 < z) (hf : f + z = d + 1) (hf0 : 0 < f)
    (hZ : ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → dist a b = 1) (hY : ∀ i, ∀ a ∈ Z, dist (x i) a = 1)
    (γ α κ S S2 H : ℝ) (hS : ∑ i, rowR T i = S) (hS2 : ∑ i, rowR T i ^ 2 = S2)
    (hH : ∑ i, rowsq T i = H) (hκ : κ = γ/n)
    (hα : α = 1/(2*z) - γ*(1/z+1/n) + γ^2/2*(1/z+1/n) - γ^2/(2*n^2)*S) :
    (n+2*n*α+2*κ*S)^2 ≤ f*(n+H+2*n*(n*α^2+2*α*κ*S+κ^2*S2)+2*(n*α+κ*S)^2+
      4*(n*α+κ*S-α*S-κ*S2)) := by
  have hzr : (0:ℝ) < z := by exact_mod_cast hz0
  have hnr : (0:ℝ) < n := by exact_mod_cast hn0
  have hfr : (0:ℝ) < f := by exact_mod_cast hf0
  have cz : Fintype.card Z = z := by rw [Fintype.card_coe,hz]
  have h11 (i : ι) : T i i = 1 := by rw [hT]; simp
  let c : E d := (z:ℝ)⁻¹ • ∑ a : Z, a.val
  let u : Z → E d := fun a => a.val - c
  have hu0 : ∑ a, u a = 0 := by
    simp only [u,sum_sub_distrib,sum_const,card_univ,cz]
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,mul_inv_cancel₀ hzr.ne',one_smul,sub_self]
  -- squared distances to the center of the simplex
  have hsum (o : E d) : ∑ a : Z, dist o a.val ^ 2 = z*⟪o-c,o-c⟫ + ∑ a, ⟪u a,u a⟫ := by
    have e (a : Z) : dist o a.val ^ 2 = ⟪o-c,o-c⟫ - 2*⟪o-c,u a⟫ + ⟪u a,u a⟫ := by
      rw [dist_eq_norm,show o - a.val = (o-c) - u a by simp [u],norm_sub_sq_real,
        real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    simp_rw [e,sum_add_distrib,sum_sub_distrib,← mul_sum,← inner_sum,hu0,inner_zero_right]
    rw [sum_const,card_univ,cz,← Nat.cast_smul_eq_nsmul ℝ,inner_smul_right,mul_zero,sub_zero]
  let Q := ∑ a, ⟪u a,u a⟫
  have hq (a : Z) : z*⟪u a,u a⟫ + Q = z - 1 := by
    have h1 := hsum a.val
    have h2 : ∑ b : Z, dist a.val b.val ^ 2 = z - 1 := by
      have e (b : Z) : dist a.val b.val ^ 2 = 1 - if a = b then 1 else 0 := by
        split
        · rename_i h; subst h; simp
        · rename_i h
          rw [hZ _ a.property _ b.property fun he => h (Subtype.ext he)]; ring
      simp_rw [e,sum_sub_distrib,sum_ite_eq,mem_univ,if_true]
      simp [hz]
    rw [h2] at h1
    exact h1.symm
  have hQ : Q = (z-1)/2 := by
    have := sum_congr rfl fun a (_ : a ∈ (univ : Finset Z)) => hq a
    simp only [sum_add_distrib,sum_const,card_univ,cz,nsmul_eq_mul,← mul_sum] at this
    change z*Q+z*Q = z*(z-1) at this
    have h3 : z*(2*Q) = z*(z-1) := by linarith
    have := mul_left_cancel₀ hzr.ne' h3
    linarith
  have hqa (a : Z) : ⟪u a,u a⟫ = (z-1)/(2*z) := by
    have := hq a
    rw [hQ] at this
    rw [eq_div_iff (by positivity)]; linarith
  let v : ι → E d := fun y => x y - c
  have hqy (y : ι) : ⟪v y,v y⟫ = (z+1)/(2*z) := by
    have h1 := hsum (x y)
    have h2 : ∑ b : Z, dist (x y) b.val ^ 2 = z := by
      have e (b : Z) : dist (x y) b.val ^ 2 = 1 := by rw [hY y _ b.property]; ring
      simp_rw [e]; simp [hz]
    rw [h2] at h1
    change (z:ℝ) = z*⟪v y,v y⟫ + Q at h1
    rw [hQ] at h1
    rw [eq_div_iff (by positivity)]; linarith
  have horth (y : ι) (a : Z) : ⟪v y,u a⟫ = 0 := by
    have h1 : dist (x y) a.val ^ 2 = 1 := by rw [hY y _ a.property]; ring
    rw [dist_eq_norm,show x y - a.val = v y - u a by simp [u,v],norm_sub_sq_real,
      ← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,hqa,hqy] at h1
    have : ((z:ℝ)+1)/(2*z) + (z-1)/(2*z) = 1 := by field_simp; ring
    linarith
  have huu (a b : Z) : ⟪u a,u b⟫ = (if a = b then 1/2 else 0) - 1/(2*z) := by
    split
    · rename_i h; subst h; rw [hqa]; field_simp
    · rename_i h
      have h1 := hZ _ a.property _ b.property fun he => h (Subtype.ext he)
      have h2 : dist a.val b.val ^ 2 = 1 := by rw [h1]; ring
      rw [dist_eq_norm,show a.val - b.val = u a - u b by simp [u],norm_sub_sq_real,
        ← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,hqa,hqa] at h2
      have : 2*(((z:ℝ)-1)/(2*z)) = 1 - 1/z := by field_simp
      have e : (1:ℝ)/(2*z) = 1/z/2 := by field_simp
      rw [e]; linarith
  -- the Gram matrix of the points
  have hvv (i j : ι) : 2*⟪v i,v j⟫ = T i j + 1/z := by
    have h1 : T i j = 1 - dist (x i) (x j) ^ 2 := hT i j
    have h2 : dist (x i) (x j) ^ 2 = ⟪v i,v i⟫ - 2*⟪v i,v j⟫ + ⟪v j,v j⟫ := by
      rw [dist_eq_norm,show x i - x j = v i - v j by simp [v],norm_sub_sq_real,
        real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    rw [hqy,hqy] at h2
    have e : 2*(((z:ℝ)+1)/(2*z)) = 1 + 1/z := by field_simp
    rw [h1,h2]; linarith
  have hsym (i j : ι) : T i j = T j i := by
    rw [hT,hT,dist_comm]
  have hR (i : ι) := sum_row h11 i
  have hTT : ∑ i, ∑ j, T i j ^ 2 = n + H := by
    simp_rw [sum_row_sq h11,sum_add_distrib,hH]
    simp [hn]
  let w : E d := (n:ℝ)⁻¹ • ∑ i, v i
  have hvw (i : ι) : 2*⟪v i,w⟫ = 1/z + (1 - rowR T i)/n := by
    have : 2*⟪v i,w⟫ = (n:ℝ)⁻¹ * ∑ j, 2*⟪v i,v j⟫ := by
      simp only [w,inner_smul_right,inner_sum,← mul_sum]; ring
    rw [this]
    simp_rw [hvv,sum_add_distrib,hR]
    rw [sum_const,card_univ,hn,nsmul_eq_mul]
    field_simp; ring
  have hww : 2*⟪w,w⟫ = 1/z + (1 - S/n)/n := by
    have : 2*⟪w,w⟫ = (n:ℝ)⁻¹ * ∑ i, 2*⟪v i,w⟫ := by
      nth_rewrite 1 [show w = (n:ℝ)⁻¹ • ∑ i, v i from rfl]
      simp only [inner_smul_left,sum_inner,← mul_sum,conj_trivial]; ring
    rw [this]
    simp_rw [hvw,sum_add_distrib,← sum_div,sum_sub_distrib,hS]
    simp only [sum_const,card_univ,hn,nsmul_eq_mul]
    field_simp
  let b : ι → E d := fun i => v i - γ • w
  let s : ι → ℝ := fun i => α + κ*rowR T i
  have hbb (i j : ι) : 2*⟪b i,b j⟫ = s i + s j + T i j := by
    have e : 2*⟪b i,b j⟫ = 2*⟪v i,v j⟫ - γ*(2*⟪v i,w⟫) - γ*(2*⟪v j,w⟫) + γ^2*(2*⟪w,w⟫) := by
      simp only [b,inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,conj_trivial]
      rw [real_inner_comm (v j) w]
      ring
    rw [e,hvv,hvw,hvw,hww]
    simp only [s,hα,hκ]
    field_simp
    ring
  have hbu (i : ι) (a : Z) : ⟪b i,u a⟫ = 0 := by
    simp only [b,w,inner_sub_left,inner_smul_left,sum_inner,horth,sum_const_zero,mul_zero,sub_zero]
  have hub (i : ι) (a : Z) : ⟪u a,b i⟫ = 0 := by rw [real_inner_comm]; exact hbu i a
  -- the trace inequality
  let A := ∑ i, ⟪b i,b i⟫
  let B := ∑ i, ∑ j, ⟪b i,b j⟫^2
  have hA0 : 0 ≤ A := sum_nonneg fun i _ => real_inner_self_nonneg
  have key : A^2 ≤ f*B := by
    let t := Real.sqrt (2*A/f)
    have ht : t^2 = 2*A/f := Real.sq_sqrt (by positivity)
    let p : ι ⊕ Z → E d := Sum.elim b fun a => t • u a
    have h1 := frame_trace p
    have e1 : ∑ i, ⟪p i,p i⟫ = A + (z-1)*(A/f) := by
      rw [Fintype.sum_sum_type]
      change A + ∑ a, ⟪t • u a,t • u a⟫ = _
      congr 1
      simp_rw [inner_smul_left,inner_smul_right,conj_trivial,hqa,sum_const,card_univ,cz,nsmul_eq_mul]
      rw [← mul_assoc t t,← sq,ht]
      field_simp
    have e2 : ∑ i, ∑ j, ⟪p i,p j⟫^2 = B + (z-1)*(A/f)^2 := by
      simp only [Fintype.sum_sum_type,p,Sum.elim_inl,Sum.elim_inr,inner_smul_right,inner_smul_left,
        conj_trivial,hbu,hub,mul_zero]
      have e3 : ∑ a : Z, ∑ b : Z, (t * (t * ⟪u a,u b⟫))^2 = (z-1)*(A/f)^2 := by
        have e4 (a b : Z) : (t * (t * ⟪u a,u b⟫))^2 =
            (t^2)^2 * ((1/4 - 1/(2*z)) * (if a = b then 1 else 0) + 1/(4*z^2)) := by
          rw [huu]
          split <;> (field_simp; ring)
        simp_rw [e4,← mul_sum,sum_add_distrib,← mul_sum,sum_ite_eq,mem_univ,if_true,sum_const,
          card_univ,cz,nsmul_eq_mul]
        rw [ht]
        field_simp
        ring
      have e5 : ∑ a : Z, ∑ b : Z, (t * (t * ⟪u b,u a⟫))^2 = (z-1)*(A/f)^2 := by
        rw [sum_comm]; exact e3
      simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sum_const_zero,add_zero,zero_add]
      first | rw [e3] | rw [e5]
    rw [e1,e2] at h1
    have hd : (d:ℝ) = f + (z-1) := by
      have : (f:ℝ)+z = d+1 := by exact_mod_cast hf
      linarith
    rw [hd] at h1
    have hx : A = f*(A/f) := by field_simp
    generalize A/f = x at h1 hx
    rw [hx] at h1 ⊢
    have hp : (0:ℝ) < f + (z-1) := by rw [← hd]; exact_mod_cast (show 0 < d by omega)
    have h2 : (f+((z:ℝ)-1))*((f+(z-1))*x^2) ≤ (f+((z:ℝ)-1))*(B+(z-1)*x^2) := by linarith
    have h3 := le_of_mul_le_mul_left h2 hp
    have h4 : f*(f*x^2) ≤ f*B := mul_le_mul_of_nonneg_left (by linarith) hfr.le
    linarith
  have hs1 : ∑ i, s i = n*α+κ*S := by
    simp only [s,sum_add_distrib,← mul_sum,hS]; simp [hn]
  have hs2 : ∑ i, s i ^ 2 = n*α^2+2*α*κ*S+κ^2*S2 := by
    have e (i : ι) : s i ^ 2 = α^2 + 2*α*κ*rowR T i + κ^2*rowR T i^2 := by simp only [s]; ring
    simp_rw [e,sum_add_distrib,← mul_sum,hS,hS2]; simp [hn]
  have hs3 : ∑ i, s i * ∑ j, T i j = n*α+κ*S-α*S-κ*S2 := by
    have e (i : ι) : s i * ∑ j, T i j = α + κ*rowR T i - α*rowR T i - κ*rowR T i^2 := by
      rw [hR]; simp only [s]; ring
    simp_rw [e,sum_sub_distrib,sum_add_distrib,← mul_sum,hS,hS2]; simp [hn]
  have hG := gram_trace (fun i j => 2*⟪b i,b j⟫) (fun i j => T i j) s hsym hbb
  rw [hTT,hs1,hs2,hs3,hn] at hG
  have hB : ∑ i, ∑ j, (2*⟪b i,b j⟫)^2 = 4*B := by
    simp only [B,mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hA : 2*A = n + 2*n*α + 2*κ*S := by
    have e (i : ι) : 2*⟪b i,b i⟫ = 2*s i + 1 := by
      rw [hbb]
      rw [h11]; ring
    simp only [A,mul_sum]
    simp_rw [e,sum_add_distrib,← mul_sum,hs1]
    simp [hn]; ring
  rw [← hA]
  rw [hB] at hG
  calc (2*A)^2 = 4*A^2 := by ring
    _ ≤ 4*(f*B) := by linarith
    _ = f*(4*B) := by ring
    _ = _ := by rw [hG]

#print axioms sphere_test
end ContactProofs.PaperA
