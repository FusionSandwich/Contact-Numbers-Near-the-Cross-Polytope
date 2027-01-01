/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Length

/-! # Elimination

Theorem `th:basin`. If every fifth power `Z t_i^5` is a polynomial of degree at most four in `t`,
then a polynomial `F(t)` is a root of one of bounded length. -/

open Finset
noncomputable section
namespace ContactProofs.PaperA

variable {R : Type*} [CommRing R] (N : Len R) {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem single_sum {κ A M : Type*} [Fintype κ] [DecidableEq κ] [Zero A] [AddCommMonoid M]
    (f : κ → A → M) (hf : ∀ b, f b 0 = 0) (b0 : κ) (a : A) :
    ∑ b, f b (if b = b0 then a else 0) = f b0 a := by
  rw [sum_eq_single b0 (fun b _ hb => by rw [if_neg hb,hf]) (by simp),if_pos rfl]

/-- Reduction of a monomial to individual exponents below five. -/
theorem reduce {Z : R} (hZ : N.ν Z ≤ 6) {g : ι → MvPolynomial ι R} (hg : ∀ i, (g i).totalDegree ≤ 4)
    {G : ℕ} (hG : ∀ i, N.many (g i) ≤ G) (D : ℕ) : ∀ γ : ι →₀ ℕ, γ.degree ≤ D →
    ∃ c : (ι → Fin 5) → R, ∑ b, N.ν (c b) ≤ (6+G)^D ∧ ∀ (e : R →+* ℝ) (t : ι → ℝ),
      (∀ i, e Z * t i^5 = (g i).eval₂ e t) →
      e Z^D * ∏ i, t i^(γ i) = ∑ b, e (c b) * ∏ i, t i^(b i : ℕ) := by
  induction D with
  | zero =>
    intro γ hγ
    have h0 : γ = 0 := (Finsupp.degree_eq_zero_iff γ).mp (Nat.le_zero.mp hγ)
    subst h0
    refine ⟨fun b => if b = 0 then 1 else 0,?_,fun e t _ => ?_⟩
    · rw [single_sum (fun _ a => N.ν a) (fun _ => N.zero)]
      simpa using N.one
    · rw [single_sum (fun (b : ι → Fin 5) (a : R) => e a * ∏ i, t i^(b i : ℕ)) (fun _ => by rw [map_zero,zero_mul])]
      simp
  | succ D ih =>
    intro γ hγ
    by_cases h : ∀ i, γ i < 5
    · let b0 : ι → Fin 5 := fun i => ⟨γ i,h i⟩
      refine ⟨fun b => if b = b0 then Z^(D+1) else 0,?_,fun e t _ => ?_⟩
      · rw [single_sum (fun _ a => N.ν a) (fun _ => N.zero)]
        exact (N.pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
      · rw [single_sum (fun (b : ι → Fin 5) (a : R) => e a * ∏ i, t i^(b i : ℕ)) (fun _ => by rw [map_zero,zero_mul]),
          map_pow]
    · push Not at h
      obtain ⟨i,hi⟩ := h
      let γ' : ι →₀ ℕ := γ - Finsupp.single i 5
      have hγ' : γ = γ' + Finsupp.single i 5 := by
        refine (tsub_add_cancel_of_le ?_).symm
        rwa [Finsupp.single_le_iff]
      have hdeg : γ'.degree + 5 = γ.degree := by
        conv_rhs => rw [hγ',map_add,Finsupp.degree_single]
      have hk : ∀ μ ∈ (g i).support, (γ'+μ).degree ≤ D := by
        intro μ hμ
        have h1 := (MvPolynomial.le_totalDegree hμ).trans (hg i)
        have h2 : μ.degree ≤ 4 := h1
        rw [map_add]
        omega
      choose! c hc1 hc2 using ih
      refine ⟨fun b => ∑ μ ∈ (g i).support, (g i).coeff μ * c (γ'+μ) b,?_,fun e t ht => ?_⟩
      · calc ∑ b, N.ν (∑ μ ∈ (g i).support, (g i).coeff μ * c (γ'+μ) b)
            ≤ ∑ b, ∑ μ ∈ (g i).support, N.ν ((g i).coeff μ) * N.ν (c (γ'+μ) b) :=
              sum_le_sum fun b _ => (N.sum _ _).trans (sum_le_sum fun μ _ => N.mul _ _)
          _ = ∑ μ ∈ (g i).support, N.ν ((g i).coeff μ) * ∑ b, N.ν (c (γ'+μ) b) := by
              rw [sum_comm]; exact sum_congr rfl fun μ _ => (mul_sum _ _ _).symm
          _ ≤ ∑ μ ∈ (g i).support, N.ν ((g i).coeff μ) * (6+G)^D :=
              sum_le_sum fun μ hμ => Nat.mul_le_mul_left _ (hc1 _ (hk μ hμ))
          _ = N.many (g i) * (6+G)^D := (sum_mul _ _ _).symm
          _ ≤ (6+G)^(D+1) := by
              rw [pow_succ']
              exact Nat.mul_le_mul_right _ ((hG i).trans (by omega))
      · have h1 : ∏ j, t j^(γ j) = (∏ j, t j^(γ' j)) * t i^5 := by
          rw [hγ']
          simp only [Finsupp.add_apply,pow_add,prod_mul_distrib]
          congr 1
          rw [prod_eq_single i (fun j _ hj => by rw [Finsupp.single_eq_of_ne hj,pow_zero]) (by simp),
            Finsupp.single_eq_same]
        have h2 : e Z^(D+1) * ∏ j, t j^(γ j) = (g i).eval₂ e t * (e Z^D * ∏ j, t j^(γ' j)) := by
          rw [h1,← ht i]; ring
        rw [h2,MvPolynomial.eval₂_eq',sum_mul]
        simp only [map_sum,map_mul,sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun μ hμ => ?_
        have h3 := hc2 (γ'+μ) (hk μ hμ) e t ht
        simp only [Finsupp.add_apply,pow_add,prod_mul_distrib] at h3
        rw [sum_congr rfl fun b _ => mul_assoc _ _ _,← mul_sum,← h3]
        ring

/-- The rows of the elimination matrix. -/
theorem eliminate_row {Z : R} (hZ : N.ν Z ≤ 6) {g : ι → MvPolynomial ι R}
    (hg : ∀ i, (g i).totalDegree ≤ 4) {G H : ℕ} (hG : ∀ i, N.many (g i) ≤ G) {F : MvPolynomial ι R}
    (hF : F.totalDegree ≤ 4) (hH : N.many F ≤ H) (a : ι → Fin 5) :
    ∃ c : (ι → Fin 5) → R, ∑ b, N.ν (c b) ≤ H*(6+G)^(4*Fintype.card ι+4) ∧
      ∀ (e : R →+* ℝ) (t : ι → ℝ), (∀ i, e Z * t i^5 = (g i).eval₂ e t) →
      e Z^(4*Fintype.card ι+4) * (F.eval₂ e t * ∏ i, t i^(a i : ℕ)) =
        ∑ b, e (c b) * ∏ i, t i^(b i : ℕ) := by
  let α : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (a i : ℕ)
  have hα : α.degree ≤ 4*Fintype.card ι := by
    rw [Finsupp.degree_eq_sum,mul_comm,← smul_eq_mul]
    exact sum_le_card_nsmul univ _ 4 fun i _ => by simp only [α,Finsupp.equivFunOnFinite_symm_apply_apply]; omega
  have hk : ∀ μ ∈ F.support, (α+μ).degree ≤ 4*Fintype.card ι+4 := by
    intro μ hμ
    have h2 : μ.degree ≤ 4 := (MvPolynomial.le_totalDegree hμ).trans hF
    rw [map_add]; omega
  choose! c hc1 hc2 using reduce N hZ hg hG (4*Fintype.card ι+4)
  refine ⟨fun b => ∑ μ ∈ F.support, F.coeff μ * c (α+μ) b,?_,fun e t ht => ?_⟩
  · calc ∑ b, N.ν (∑ μ ∈ F.support, F.coeff μ * c (α+μ) b)
        ≤ ∑ b, ∑ μ ∈ F.support, N.ν (F.coeff μ) * N.ν (c (α+μ) b) :=
          sum_le_sum fun b _ => (N.sum _ _).trans (sum_le_sum fun μ _ => N.mul _ _)
      _ = ∑ μ ∈ F.support, N.ν (F.coeff μ) * ∑ b, N.ν (c (α+μ) b) := by
          rw [sum_comm]; exact sum_congr rfl fun μ _ => (mul_sum _ _ _).symm
      _ ≤ ∑ μ ∈ F.support, N.ν (F.coeff μ) * (6+G)^(4*Fintype.card ι+4) :=
          sum_le_sum fun μ hμ => Nat.mul_le_mul_left _ (hc1 _ (hk μ hμ))
      _ = N.many F * (6+G)^(4*Fintype.card ι+4) := (sum_mul _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ hH
  · rw [MvPolynomial.eval₂_eq',sum_mul,mul_sum]
    simp only [map_sum,map_mul,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun μ hμ => ?_
    have h3 := hc2 (α+μ) (hk μ hμ) e t ht
    simp only [Finsupp.add_apply,pow_add,prod_mul_distrib] at h3
    rw [sum_congr rfl fun b _ => mul_assoc _ _ _,← mul_sum,← h3]
    have h4 : ∀ i, α i = a i := fun i => rfl
    simp only [h4]
    ring

open Polynomial in
/-- Evaluation of the outer variable at `z` and of the inner one at `y`. -/
def ev (z y : ℝ) : ℤ[X][X] →+* ℝ :=
  eval₂RingHom (eval₂RingHom (Int.castRingHom ℝ) y) z

open Polynomial in
/-- The resultant: a nonzero polynomial of bounded length which vanishes at `(z, F(t))`. -/
theorem eliminate {Z : ℤ[X]} (hZ : Len.ints.poly.ν Z ≤ 6) (hZ1 : Z.eval₂ (Int.castRingHom ℝ) 1 ≠ 0)
    {g : ι → MvPolynomial ι ℤ[X]} (hg : ∀ i, (g i).totalDegree ≤ 4) {G H : ℕ}
    (hG : ∀ i, Len.ints.poly.many (g i) ≤ G) {F : MvPolynomial ι ℤ[X]} (hF : F.totalDegree ≤ 4)
    (hH : Len.ints.poly.many F ≤ H) :
    ∃ P : ℤ[X][X], P ≠ 0 ∧ Len.ints.poly.poly.ν P ≤ (5^Fintype.card ι).factorial *
        (6^(4*Fintype.card ι+4) + H*(6+G)^(4*Fintype.card ι+4))^(5^Fintype.card ι) ∧
      ∀ (z : ℝ) (t : ι → ℝ), (∀ i, Z.eval₂ (Int.castRingHom ℝ) z * t i^5 =
          (g i).eval₂ (eval₂RingHom (Int.castRingHom ℝ) z) t) →
        ev z (F.eval₂ (eval₂RingHom (Int.castRingHom ℝ) z) t) P = 0 := by
  classical
  choose c hc1 hc2 using eliminate_row Len.ints.poly hZ hg hG hF hH
  set L := 4*Fintype.card ι+4
  let φ : ℤ[X] →+* ℤ[X][X] := mapRingHom (C : ℤ →+* ℤ[X])
  have hφ (a : ℤ[X]) : Len.ints.poly.poly.ν (φ a) ≤ Len.ints.poly.ν a :=
    Len.ints.poly_map Len.ints.poly C Len.ints.poly_C a
  have hev (z y : ℝ) (a : ℤ[X]) : ev z y (φ a) = a.eval₂ (Int.castRingHom ℝ) z := by
    change eval₂ _ z (map C a) = _
    rw [eval₂_map]
    refine congrArg (fun f : ℤ →+* ℝ => a.eval₂ f z) (RingHom.ext_int _ _)
  let M : Matrix (ι → Fin 5) (ι → Fin 5) ℤ[X][X] :=
    Matrix.of fun a b => (if a = b then φ Z^L * C X else 0) - φ (c a b)
  have hdet (z y : ℝ) : ev z y M.det = (Matrix.of fun a b : ι → Fin 5 =>
      (if a = b then (Z.eval₂ (Int.castRingHom ℝ) z)^L * y else 0) -
        (c a b).eval₂ (Int.castRingHom ℝ) z).det := by
    rw [RingHom.map_det]
    congr 1
    ext a b
    simp only [M,RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.of_apply]
    rw [map_sub,hev]
    split_ifs
    · rw [map_mul,map_pow,hev]
      congr 2
      simp [ev]
    · rw [map_zero]
  refine ⟨M.det,fun h0 => ?_,?_,fun z t ht => ?_⟩
  · let A : Matrix (ι → Fin 5) (ι → Fin 5) ℝ := Matrix.of fun a b => (c a b).eval₂ (Int.castRingHom ℝ) 1
    have h1 : A.charpoly = 0 := by
      refine eq_zero_of_infinite_isRoot _ (Set.infinite_univ.mono fun x _ => ?_)
      change A.charpoly.eval x = 0
      have h2 := hdet 1 (x/(Z.eval₂ (Int.castRingHom ℝ) 1)^L)
      rw [h0,map_zero,mul_div_cancel₀ _ (pow_ne_zero _ hZ1)] at h2
      rw [Matrix.eval_charpoly,h2]
      congr 1
    exact A.charpoly_monic.ne_zero h1
  · have hJ : Fintype.card (ι → Fin 5) = 5^Fintype.card ι := by simp
    rw [Matrix.det_apply]
    refine (Len.ints.poly.poly.sum _ _).trans ?_
    have hrow (a b) : Len.ints.poly.poly.ν (M a b) ≤ 6^L + H*(6+G)^L := by
      refine (Len.ints.poly.poly.sub _ _).trans (Nat.add_le_add ?_ ?_)
      · split_ifs
        · refine (Len.ints.poly.poly.mul _ _).trans ?_
          have h1 : Len.ints.poly.poly.ν (C X : ℤ[X][X]) ≤ 1 :=
            (Len.ints.poly.poly_C _).trans Len.ints.poly_X
          have h2 : Len.ints.poly.poly.ν (φ Z^L) ≤ 6^L :=
            (Len.ints.poly.poly.pow _ _).trans (Nat.pow_le_pow_left ((hφ Z).trans hZ) _)
          calc _ ≤ 6^L*1 := Nat.mul_le_mul h2 h1
            _ = _ := mul_one _
        · rw [Len.ints.poly.poly.zero]; exact Nat.zero_le _
      · refine (hφ _).trans (le_trans ?_ (hc1 a))
        exact single_le_sum (f := fun b => Len.ints.poly.ν (c a b)) (fun _ _ => Nat.zero_le _) (mem_univ b)
    have hperm (σ : Equiv.Perm (ι → Fin 5)) :
        Len.ints.poly.poly.ν (Equiv.Perm.sign σ • ∏ i, M (σ i) i) ≤
          (6^L + H*(6+G)^L)^(5^Fintype.card ι) := by
      have h1 : Len.ints.poly.poly.ν (Equiv.Perm.sign σ • ∏ i, M (σ i) i) =
          Len.ints.poly.poly.ν (∏ i, M (σ i) i) := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
        · rw [one_smul]
        · rw [Units.neg_smul,one_smul,Len.ints.poly.poly.neg]
      rw [h1]
      refine (Len.ints.poly.poly.prod _ _).trans ?_
      refine (prod_le_prod fun i _ => hrow (σ i) i).trans ?_
      rw [prod_const,card_univ,hJ]
    refine (sum_le_sum fun σ _ => hperm σ).trans ?_
    rw [sum_const,card_univ,Fintype.card_perm,hJ,smul_eq_mul]
  · rw [hdet]
    by_contra hne
    have h1 := Matrix.eq_zero_of_mulVec_eq_zero hne (v := fun b => ∏ i, t i^(b i : ℕ)) (by
      ext a
      have h2 := hc2 a (eval₂RingHom (Int.castRingHom ℝ) z) t ht
      simp only [coe_eval₂RingHom] at h2
      change ∑ b, ((if a = b then _ else 0) - _) * _ = (0:ℝ)
      simp only [sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq,mem_univ,if_true]
      rw [← h2]
      ring)
    have h3 := congrFun h1 (fun _ => 0)
    simp at h3

open Polynomial in
/-- A nonzero integer polynomial of length at most `A` has no root in `(0, 1/A)`. -/
theorem root_large {q : ℤ[X]} (hq : q ≠ 0) {A : ℕ} (hA : Len.ints.poly.ν q ≤ A) {μ : ℝ} (h0 : 0 < μ)
    (h1 : μ ≤ 1) (h : q.eval₂ (Int.castRingHom ℝ) μ = 0) : 1 ≤ A*μ := by
  obtain ⟨m,r,rfl,hr,hl⟩ := Len.ints.strip hq
  rw [eval₂_mul,eval₂_pow,eval₂_X] at h
  have h2 : r.eval₂ (Int.castRingHom ℝ) μ = 0 := (mul_eq_zero.mp h).resolve_left (by positivity)
  rw [eval₂_eq_sum_range,sum_range_succ',pow_zero,mul_one] at h2
  have h3 : (1:ℝ) ≤ |(r.coeff 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hr
  have h4 : |(r.coeff 0 : ℝ)| = |∑ i ∈ range r.natDegree, (r.coeff (i+1) : ℝ)*μ^(i+1)| := by
    rw [← abs_neg]; congr 1
    have : (Int.castRingHom ℝ) (r.coeff 0) = (r.coeff 0 : ℝ) := rfl
    rw [this] at h2
    have h5 : ∑ i ∈ range r.natDegree, (Int.castRingHom ℝ) (r.coeff (i+1))*μ^(i+1) =
        ∑ i ∈ range r.natDegree, (r.coeff (i+1) : ℝ)*μ^(i+1) := rfl
    rw [h5] at h2
    linarith
  have h5 : |∑ i ∈ range r.natDegree, (r.coeff (i+1) : ℝ)*μ^(i+1)| ≤
      ∑ i ∈ range r.natDegree, ((r.coeff (i+1)).natAbs : ℝ)*μ := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul,abs_of_pos (pow_pos h0 _),Nat.cast_natAbs,Int.cast_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact pow_le_of_le_one h0.le h1 (by omega)
  have h6 : ∑ i ∈ range r.natDegree, (r.coeff (i+1)).natAbs ≤ A := by
    refine le_trans ?_ (hl.trans hA)
    change _ ≤ Len.ints.coeffs r
    rw [Len.ints.coeffs_of (s := range (r.natDegree+1)) supp_subset_range_natDegree_succ,
      sum_range_succ']
    exact Nat.le_add_right _ _
  have h7 : (∑ i ∈ range r.natDegree, ((r.coeff (i+1)).natAbs : ℝ)) ≤ A := by exact_mod_cast h6
  rw [← sum_mul] at h5
  have := mul_le_mul_of_nonneg_right h7 h0.le
  linarith

#print axioms eliminate
#print axioms root_large
end ContactProofs.PaperA
