/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FrameTrace
import ContactProofs.PaperA.LevelFive

/-! # The centered Gram matrix

The Cauchy-Schwarz inequality for the eigenvalues of the centered Gram matrix, in terms of the row
sums and the squared row sums of the noncontact matrix, and the comparison of the two in a row
whose three largest squared weights have sum at most one. -/

open Classical Matrix Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {ι : Type*} [Fintype ι] {T : Matrix ι ι ℝ} {x : ι → E d}

/-- The negative of the sum of the entries of a row away from the diagonal. -/
def rowR (T : Matrix ι ι ℝ) (i : ι) : ℝ := ∑ j ∈ nb T i, -T i j

theorem sum_row (h1 : ∀ i, T i i = 1) (i : ι) : ∑ j, T i j = 1 - rowR T i := by
  rw [rowR,sum_neg_distrib,sub_neg_eq_add,← add_sum_erase univ (fun j => T i j) (mem_univ i),h1]
  congr 1
  refine (sum_subset (fun j hj => mem_erase.mpr ⟨(mem_nb.mp hj).1,mem_univ _⟩) fun j hj hn => ?_).symm
  by_contra h
  exact hn (mem_nb.mpr ⟨(mem_erase.mp hj).1,h⟩)

theorem sum_row_sq (h1 : ∀ i, T i i = 1) (i : ι) : ∑ j, T i j ^ 2 = 1 + rowsq T i := by
  rw [rowsq_eq,← add_sum_erase univ (fun j => T i j ^ 2) (mem_univ i),h1,one_pow]
  congr 1
  refine (sum_subset (fun j hj => mem_erase.mpr ⟨(mem_nb.mp hj).1,mem_univ _⟩) fun j hj hn => ?_).symm
  by_contra h
  exact hn (mem_nb.mpr ⟨(mem_erase.mp hj).1,fun he => h (by rw [he]; ring)⟩)

theorem gram_trace (G : ι → ι → ℝ) (M : ι → ι → ℝ) (s : ι → ℝ)
    (hs : ∀ i j, M i j = M j i) (hG : ∀ i j, G i j = s i + s j + M i j) :
    ∑ i, ∑ j, G i j ^ 2 = (∑ i, ∑ j, M i j ^ 2) + 2*Fintype.card ι * ∑ i, s i ^ 2 +
      2*(∑ i, s i)^2 + 4*∑ i, s i * ∑ j, M i j := by
  have e (i j : ι) : G i j ^ 2 = M i j ^ 2 + (s i ^2 + s j^2) + 2*(s i * s j) +
      2*(s i * M i j) + 2*(s j * M j i) := by rw [hG,hs j i]; ring
  simp_rw [e,sum_add_distrib,← mul_sum]
  have e1 : ∑ i : ι, ∑ _j : ι, s i ^ 2 = Fintype.card ι * ∑ i, s i ^ 2 := by
    simp [mul_sum]
  have e2 : ∑ _i : ι, ∑ j : ι, s j ^ 2 = Fintype.card ι * ∑ i, s i ^ 2 := by
    simp
  have e3 : ∑ i, s i * ∑ j, s j = (∑ i, s i)^2 := by rw [← sum_mul,sq]
  have e4 : ∑ i, ∑ j, s j * M j i = ∑ i, s i * ∑ j, M i j := by
    rw [sum_comm]; exact sum_congr rfl fun i _ => by rw [mul_sum]
  rw [e1,e2,e3,e4]
  ring

/-- The rank test, before any estimate. The sums are not normalized. -/
theorem rank_test (hT : ∀ i j, T i j = 1 - dist (x i) (x j) ^ 2) {m : ℕ} (hm : Fintype.card ι = m) (hm0 : 0 < m) :
    ((m:ℝ)*(m-1) + ∑ i, rowR T i)^2 ≤ d * ((m:ℝ)^2*(m - 1 + ∑ i, rowsq T i)
      + 2*m*(∑ i, rowR T i) - 2*m*(∑ i, rowR T i ^ 2) + (∑ i, rowR T i)^2) := by
  have hmr : (0:ℝ) < m := by exact_mod_cast hm0
  have h11 (i : ι) : T i i = 1 := by rw [hT]; simp
  let c : E d := (m:ℝ)⁻¹ • ∑ i, x i
  let p : ι → E d := fun i => x i - c
  have hp : ∑ i, p i = 0 := by
    simp only [p,sum_sub_distrib,sum_const,card_univ,hm]
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,mul_inv_cancel₀ hmr.ne',one_smul,sub_self]
  let q : ι → ℝ := fun i => ⟪p i,p i⟫
  have hdist (i j : ι) : 2*⟪p i,p j⟫ = q i + q j - (1 - T i j) := by
    have h1 := hT i j
    have h2 : dist (x i) (x j) ^ 2 = q i - 2*⟪p i,p j⟫ + q j := by
      rw [dist_eq_norm,show x i - x j = p i - p j by simp [p],norm_sub_sq_real]
      simp only [q,real_inner_self_eq_norm_sq]
    rw [h1,h2]; ring
  have hR (i : ι) := sum_row h11 i
  let Q := ∑ i, q i
  have hrow (i : ι) : m * q i + Q = m - 1 + rowR T i := by
    have h1 : ∑ j, 2*⟪p i,p j⟫ = 0 := by
      rw [← mul_sum,← inner_sum,hp,inner_zero_right,mul_zero]
    simp_rw [hdist,sum_sub_distrib,sum_add_distrib,hR] at h1
    simp only [sum_const,card_univ,hm,nsmul_eq_mul,mul_one] at h1
    change m * q i + Q - (m - (1 - rowR T i)) = 0 at h1
    linarith
  have hQ : 2*m*Q = m*(m-1) + ∑ i, rowR T i := by
    have := sum_congr rfl fun i (_ : i ∈ (univ : Finset ι)) => hrow i
    simp only [sum_add_distrib,sum_const,card_univ,hm,nsmul_eq_mul,← mul_sum] at this
    change m*Q+m*Q = m*(m-1) + ∑ i, rowR T i at this
    linarith
  have hf := frame_trace p
  have hsq : ∑ i, ∑ j, ⟪p i,p j⟫^2 = (∑ i, ∑ j, (2*⟪p i,p j⟫)^2)/4 := by
    rw [sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_div]
    exact sum_congr rfl fun j _ => by ring
  have hsym (i j : ι) : T i j = T j i := by
    rw [hT,hT,dist_comm]
  have hG := gram_trace (fun i j => 2*⟪p i,p j⟫) (fun i j => T i j) (fun i => q i - 1/2) hsym
    (fun i j => by rw [hdist]; ring)
  have hsqT : ∑ i, ∑ j, T i j ^ 2 = m + ∑ i, rowsq T i := by
    simp_rw [sum_row_sq h11,sum_add_distrib]
    simp [hm]
  have hs1 : ∑ i, (q i - 1/2) = Q - m/2 := by
    rw [sum_sub_distrib,sum_const,card_univ,hm,nsmul_eq_mul]
    change Q - m*(1/2) = _; ring
  have hq (i : ι) : q i - 1/2 = (m/2 - 1 - Q + rowR T i)/m := by
    rw [eq_div_iff hmr.ne']; linarith [hrow i]
  let S := ∑ i, rowR T i
  let S2 := ∑ i, rowR T i ^ 2
  let a := m/2 - 1 - Q
  have hs2 : ∑ i, (q i - 1/2)^2 = (m*a^2 + 2*a*S + S2)/m^2 := by
    simp_rw [hq,div_pow]
    rw [← sum_div]
    congr 1
    have e (i : ι) : (m/2 - 1 - Q + rowR T i)^2 = a^2 + 2*a*rowR T i + rowR T i^2 := by
      simp only [a]; ring
    simp_rw [e,sum_add_distrib,← mul_sum]
    simp [hm,S,S2]
  have hs3 : ∑ i, (q i - 1/2) * ∑ j, T i j = (m*a + S - a*S - S2)/m := by
    simp_rw [hq,hR]
    rw [eq_div_iff hmr.ne',sum_mul]
    have e (i : ι) : (m/2 - 1 - Q + rowR T i)/m * (1 - rowR T i) * m =
        a + rowR T i - a*rowR T i - rowR T i^2 := by
      field_simp; simp only [a]; ring
    simp_rw [e,sum_sub_distrib,sum_add_distrib,← mul_sum]
    simp [hm,S,S2]
  rw [hsqT,hs1,hs2,hs3,hm] at hG
  rw [hsq] at hf
  change Q^2 ≤ _ at hf
  have hQ' : Q = (m*(m-1)+S)/(2*m) := by rw [eq_div_iff (by positivity)]; linarith
  have hG' : m^2 * ∑ i, ∑ j, (2*⟪p i,p j⟫)^2 = m^2*(m-1+∑ i, rowsq T i) + 2*m*S - 2*m*S2 + S^2 := by
    rw [hG]
    change m^2*(m + ∑ i, rowsq T i + 2*m*((m*a^2 + 2*a*S + S2)/m^2) + 2*(Q-m/2)^2 +
      4*((m*a + S - a*S - S2)/m)) = _
    simp only [a]
    rw [hQ']
    field_simp
    ring
  have h1 : (2*m*Q)^2 ≤ d * (m^2 * ∑ i, ∑ j, (2*⟪p i,p j⟫)^2) := by
    have := mul_le_mul_of_nonneg_left hf (show (0:ℝ) ≤ 4*m^2 by positivity)
    linarith
  rw [hQ,hG'] at h1
  exact h1

/-! ### Rows -/

theorem peel {α : Type*} (w : α → ℝ) (A : Finset α) (h0 : ∀ a ∈ A, 0 ≤ w a) :
    ∃ (x : ℝ) (B : Finset α), B ⊆ A ∧ B.card = A.card - 1 ∧ (A \ B).card ≤ 1 ∧ 0 ≤ x ∧
      ((x = 0 ∨ ∃ a ∈ A, x = w a) ∧ ∀ b ∈ B, w b ≤ x) ∧ ∑ a ∈ A, w a = x + ∑ a ∈ B, w a ∧
      ∑ a ∈ A, w a ^ 2 = x^2 + ∑ a ∈ B, w a ^ 2 := by
  by_cases h : A.Nonempty
  · obtain ⟨a,ha,hmax⟩ := exists_max_image A w h
    refine ⟨w a,A.erase a,erase_subset _ _,card_erase_of_mem ha,?_,h0 a ha,
      ⟨Or.inr ⟨a,ha,rfl⟩,fun b hb => hmax b (mem_of_mem_erase hb)⟩,(add_sum_erase A w ha).symm,
      (add_sum_erase A (fun a => w a ^2) ha).symm⟩
    rw [card_sdiff_of_subset (erase_subset _ _),card_erase_of_mem ha]
    omega
  · rw [not_nonempty_iff_eq_empty.mp h]
    exact ⟨0,∅,Subset.rfl,rfl,by simp,le_rfl,⟨Or.inl rfl,by simp⟩,by simp,by simp⟩

/-- At most six weights, and three of them never have squared sum above one. -/
theorem row_square {α : Type*} (w : α → ℝ) (A : Finset α) (h0 : ∀ a ∈ A, 0 ≤ w a)
    (hA : A.card ≤ 6) (hc : ∀ B ⊆ A, B.card ≤ 3 → ∑ a ∈ B, w a ^ 2 ≤ 1) :
    11 * ∑ a ∈ A, w a ^ 2 ≤ (∑ a ∈ A, w a)^2 + 10 := by
  obtain ⟨x1,B1,s1,c1,d1,p1,m1,e1,f1⟩ := peel w A h0
  obtain ⟨x2,B2,s2,c2,d2,p2,m2,e2,f2⟩ := peel w B1 fun a ha => h0 a (s1 ha)
  obtain ⟨x3,B3,s3,c3,d3,p3,m3,e3,f3⟩ := peel w B2 fun a ha => h0 a (s1 (s2 ha))
  obtain ⟨x4,B4,s4,c4,d4,p4,m4,e4,f4⟩ := peel w B3 fun a ha => h0 a (s1 (s2 (s3 ha)))
  obtain ⟨x5,B5,s5,c5,d5,p5,m5,e5,f5⟩ := peel w B4 fun a ha => h0 a (s1 (s2 (s3 (s4 ha))))
  obtain ⟨x6,B6,s6,c6,d6,p6,m6,e6,f6⟩ := peel w B5 fun a ha => h0 a (s1 (s2 (s3 (s4 (s5 ha)))))
  have hB6 : B6 = ∅ := card_eq_zero.mp (by omega)
  subst hB6
  have hsd : ∑ a ∈ A \ B3, w a ^2 = x1^2 + x2^2 + x3^2 := by
    have := sum_sdiff (f := fun a => w a ^2) (s3.trans (s2.trans s1))
    linarith
  have h3 := hc (A \ B3) sdiff_subset (by
    rw [card_sdiff_of_subset (s3.trans (s2.trans s1))]
    rw [card_sdiff_of_subset s1] at d1
    rw [card_sdiff_of_subset s2] at d2
    rw [card_sdiff_of_subset s3] at d3
    omega)
  rw [hsd] at h3
  have key {x y : ℝ} {B : Finset α} (hx : 0 ≤ x) (hm : ∀ b ∈ B, w b ≤ x)
      (hy : y = 0 ∨ ∃ a ∈ B, y = w a) : y ≤ x := by
    rcases hy with rfl | ⟨a,ha,rfl⟩
    · exact hx
    · exact hm a ha
  have k2 := key p1 m1.2 m2.1
  have k3 := key p2 m2.2 m3.1
  have k4 := key p3 m3.2 m4.1
  have k5 := key p4 m4.2 m5.1
  have k6 := key p5 m5.2 m6.1
  simp only [sum_empty,add_zero] at e6 f6
  have e : ∑ a ∈ A, w a = x1+x2+x3+x4+x5+x6 := by linarith
  have f : ∑ a ∈ A, w a ^2 = x1^2+x2^2+x3^2+x4^2+x5^2+x6^2 := by linarith
  rw [e,f]
  have t {x y : ℝ} (hy : 0 ≤ y) (h : y ≤ x) : y^2 ≤ x*y := by
    rw [sq]; exact mul_le_mul_of_nonneg_right h hy
  have a3 := k3.trans k2
  have b3 := k4.trans k3; have b2 := b3.trans k2
  have g4 := k5.trans k4; have g3 := g4.trans k3; have g2 := g3.trans k2
  have q5 := k6.trans k5; have q4 := q5.trans k4; have q3 := q4.trans k3; have q2 := q3.trans k2
  have s1 := t p2 k2
  have s2 := t p3 k3; have s3 := t p3 a3
  have s4 := t p4 k4; have s5 := t p4 b3; have s6 := t p4 b2
  have s7 := t p5 k5; have s8 := t p5 g4; have s9 := t p5 g3; have s10 := t p5 g2
  have s11 := t p6 k6; have s12 := t p6 q5; have s13 := t p6 q4; have s14 := t p6 q3
  have s15 := t p6 q2
  have r1 := pow_le_pow_left₀ p3 k3 2
  have r2 := pow_le_pow_left₀ p4 k4 2
  have r3 := pow_le_pow_left₀ p5 k5 2
  have ex : (x1+x2+x3+x4+x5+x6)^2 = x1^2+x2^2+x3^2+x4^2+x5^2+x6^2 + 2*(x1*x2+x2*x3+x1*x3+
      x3*x4+x2*x4+x1*x4+x4*x5+x3*x5+x2*x5+x1*x5+x5*x6+x4*x6+x3*x6+x2*x6+x1*x6) := by ring
  rw [ex]
  linarith

end ContactProofs.PaperA
