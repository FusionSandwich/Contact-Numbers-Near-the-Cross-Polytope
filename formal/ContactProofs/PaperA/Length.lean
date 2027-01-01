/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import Mathlib

/-! # Coefficient norms

Theorem `th:basin`. The sum of the absolute values of the coefficients, for polynomials in one
and in several variables over a ring that already carries such a norm. -/

open Finset
noncomputable section
namespace ContactProofs.PaperA

/-- A subadditive and submultiplicative natural number valued length. -/
structure Len (R : Type*) [CommRing R] where
  ν : R → ℕ
  zero : ν 0 = 0
  one : ν 1 ≤ 1
  neg : ∀ a, ν (-a) = ν a
  add : ∀ a b, ν (a+b) ≤ ν a + ν b
  mul : ∀ a b, ν (a*b) ≤ ν a * ν b

namespace Len
variable {R : Type*} [CommRing R] (N : Len R)

theorem sub (a b : R) : N.ν (a-b) ≤ N.ν a + N.ν b := by
  rw [sub_eq_add_neg,← N.neg b]; exact N.add _ _

theorem sum {κ : Type*} (s : Finset κ) (f : κ → R) : N.ν (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N.ν (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [N.zero]
  | insert a s ha ih => rw [sum_insert ha,sum_insert ha]; exact (N.add _ _).trans (by omega)

theorem prod {κ : Type*} (s : Finset κ) (f : κ → R) : N.ν (∏ i ∈ s, f i) ≤ ∏ i ∈ s, N.ν (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [N.one]
  | insert a s ha ih =>
    rw [prod_insert ha,prod_insert ha]; exact (N.mul _ _).trans (Nat.mul_le_mul_left _ ih)

theorem pow (a : R) (k : ℕ) : N.ν (a^k) ≤ N.ν a^k := by
  have := N.prod (range k) fun _ => a
  simpa using this

theorem nat (k : ℕ) : N.ν (k:R) ≤ k := by
  induction k with
  | zero => simp [N.zero]
  | succ k ih => push_cast; exact (N.add _ _).trans (by have := N.one; omega)

theorem int (k : ℤ) : N.ν (k:R) ≤ k.natAbs := by
  obtain ⟨m,rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simpa using N.nat m
  · push_cast; rw [N.neg]; simpa using N.nat m

/-- The absolute value on the integers. -/
def ints : Len ℤ where
  ν := Int.natAbs
  zero := rfl
  one := le_rfl
  neg := Int.natAbs_neg
  add := Int.natAbs_add_le
  mul a b := (Int.natAbs_mul a b).le

/-- The sum of the lengths of the coefficients. -/
def coeffs (p : Polynomial R) : ℕ := ∑ i ∈ p.support, N.ν (p.coeff i)

theorem coeffs_of {p : Polynomial R} {s : Finset ℕ} (h : p.support ⊆ s) :
    N.coeffs p = ∑ i ∈ s, N.ν (p.coeff i) :=
  sum_subset h fun i _ hi => by rw [Polynomial.notMem_support_iff.mp hi,N.zero]

theorem coeffs_add (p q : Polynomial R) : N.coeffs (p+q) ≤ N.coeffs p + N.coeffs q := by
  classical
  rw [N.coeffs_of (Polynomial.support_add (p := p) (q := q)),N.coeffs_of (p := p) subset_union_left,
    N.coeffs_of (p := q) subset_union_right,← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [Polynomial.coeff_add]; exact N.add _ _

theorem coeffs_monomial (k : ℕ) (a : R) : N.coeffs (Polynomial.monomial k a) ≤ N.ν a := by
  rw [N.coeffs_of (Polynomial.support_monomial' k a),sum_singleton,Polynomial.coeff_monomial_same]

theorem coeffs_sum {κ : Type*} (s : Finset κ) (f : κ → Polynomial R) :
    N.coeffs (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N.coeffs (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffs]
  | insert a s ha ih => rw [sum_insert ha,sum_insert ha]; exact (N.coeffs_add _ _).trans (by omega)

theorem coeffs_mul (p q : Polynomial R) : N.coeffs (p*q) ≤ N.coeffs p * N.coeffs q := by
  rw [Polynomial.mul_eq_sum_sum]
  refine (N.coeffs_sum _ _).trans ?_
  rw [coeffs,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [Polynomial.sum]
  refine (N.coeffs_sum _ _).trans ?_
  rw [coeffs,mul_sum]
  exact sum_le_sum fun j _ => (N.coeffs_monomial _ _).trans (N.mul _ _)

/-- The length on polynomials in one more variable. -/
def poly : Len (Polynomial R) where
  ν := N.coeffs
  zero := by simp [coeffs]
  one := by
    rw [← Polynomial.C_1,← Polynomial.monomial_zero_left]
    exact (N.coeffs_monomial _ _).trans N.one
  neg p := by simp [coeffs,N.neg]
  add := N.coeffs_add
  mul := N.coeffs_mul

theorem poly_C (a : R) : N.poly.ν (Polynomial.C a) ≤ N.ν a := by
  rw [← Polynomial.monomial_zero_left]; exact N.coeffs_monomial _ _

theorem poly_X : N.poly.ν (Polynomial.X : Polynomial R) ≤ 1 := by
  rw [← Polynomial.monomial_one_one_eq_X]; exact (N.coeffs_monomial _ _).trans N.one

theorem poly_coeff (p : Polynomial R) (i : ℕ) : N.ν (p.coeff i) ≤ N.poly.ν p := by
  change _ ≤ N.coeffs p
  by_cases h : i ∈ p.support
  · exact single_le_sum (f := fun i => N.ν (p.coeff i)) (fun _ _ => Nat.zero_le _) h
  · rw [Polynomial.notMem_support_iff.mp h,N.zero]; exact Nat.zero_le _

theorem poly_map {S : Type*} [CommRing S] (M : Len S) (f : R →+* S) (h : ∀ a, M.ν (f a) ≤ N.ν a)
    (p : Polynomial R) : M.poly.ν (p.map f) ≤ N.poly.ν p := by
  change M.coeffs _ ≤ N.coeffs p
  rw [M.coeffs_of (Polynomial.support_map_subset f p)]
  exact sum_le_sum fun i _ => by rw [Polynomial.coeff_map]; exact h _

/-- A nonzero polynomial without its power of the variable. -/
theorem strip {p : Polynomial R} (hp : p ≠ 0) : ∃ (m : ℕ) (q : Polynomial R),
    p = Polynomial.X^m*q ∧ q.coeff 0 ≠ 0 ∧ N.poly.ν q ≤ N.poly.ν p := by
  obtain ⟨m,q,h1,h2⟩ : ∃ (m : ℕ) (q : Polynomial R), p = Polynomial.X^m*q ∧ q.coeff 0 ≠ 0 := by
    have h := Polynomial.X_pow_dvd_iff (f := p) (n := p.natTrailingDegree) |>.mpr
      fun k hk => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hk
    obtain ⟨q,hq⟩ := h
    refine ⟨_,q,hq,fun h0 => hp ?_⟩
    have h1 : p.coeff p.natTrailingDegree = 0 := by
      generalize p.natTrailingDegree = k at hq ⊢
      rw [hq,Polynomial.coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,h0]
    exact Polynomial.trailingCoeff_eq_zero.mp h1
  refine ⟨m,q,h1,h2,?_⟩
  change N.coeffs q ≤ N.coeffs p
  have h3 (i : ℕ) : q.coeff i = p.coeff (i+m) := by rw [h1,Polynomial.coeff_X_pow_mul]
  unfold coeffs
  rw [sum_congr rfl fun i _ => by rw [h3]]
  refine (sum_map q.support (addRightEmbedding m) fun i => N.ν (p.coeff i)).symm.le.trans ?_
  refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Nat.zero_le _
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
  rw [Polynomial.mem_support_iff] at hi ⊢
  rw [addRightEmbedding_apply,← h3]; exact hi

/-! ### Several variables -/

variable {ι : Type*}

/-- The sum of the lengths of the coefficients. -/
def many (p : MvPolynomial ι R) : ℕ := ∑ i ∈ p.support, N.ν (p.coeff i)

theorem many_of {p : MvPolynomial ι R} {s : Finset (ι →₀ ℕ)} (h : p.support ⊆ s) :
    N.many p = ∑ i ∈ s, N.ν (p.coeff i) :=
  sum_subset h fun i _ hi => by rw [MvPolynomial.notMem_support_iff.mp hi,N.zero]

theorem many_add (p q : MvPolynomial ι R) : N.many (p+q) ≤ N.many p + N.many q := by
  classical
  rw [N.many_of (MvPolynomial.support_add (p := p) (q := q)),N.many_of (p := p) subset_union_left,
    N.many_of (p := q) subset_union_right,← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [MvPolynomial.coeff_add]; exact N.add _ _

theorem many_neg (p : MvPolynomial ι R) : N.many (-p) = N.many p := by
  simp [many,MvPolynomial.support_neg,N.neg]

theorem many_monomial (k : ι →₀ ℕ) (a : R) : N.many (MvPolynomial.monomial k a) ≤ N.ν a := by
  classical
  rw [N.many_of MvPolynomial.support_monomial_subset,sum_singleton,MvPolynomial.coeff_monomial,
    if_pos rfl]

theorem many_sum {κ : Type*} (s : Finset κ) (f : κ → MvPolynomial ι R) :
    N.many (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N.many (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [many]
  | insert a s ha ih => rw [sum_insert ha,sum_insert ha]; exact (N.many_add _ _).trans (by omega)

theorem many_mul (p q : MvPolynomial ι R) : N.many (p*q) ≤ N.many p * N.many q := by
  rw [MvPolynomial.mul_def]
  refine (N.many_sum _ _).trans ?_
  rw [many,sum_mul]
  refine sum_le_sum fun i _ => ?_
  refine (N.many_sum _ _).trans ?_
  rw [many,mul_sum]
  exact sum_le_sum fun j _ => (N.many_monomial _ _).trans (N.mul _ _)

/-- The length on polynomials in several variables. -/
def multi : Len (MvPolynomial ι R) where
  ν := N.many
  zero := by simp [many]
  one := by
    rw [← MvPolynomial.C_1,MvPolynomial.C_apply]
    exact (N.many_monomial _ _).trans N.one
  neg := N.many_neg
  add := N.many_add
  mul := N.many_mul

theorem multi_X (i : ι) : (N.multi : Len (MvPolynomial ι R)).ν (MvPolynomial.X i) ≤ 1 :=
  (N.many_monomial _ _).trans N.one

theorem multi_map {S : Type*} [CommRing S] (M : Len S) (f : R →+* S) (h : ∀ a, M.ν (f a) ≤ N.ν a)
    (p : MvPolynomial ι R) : M.many (p.map f) ≤ N.many p := by
  rw [M.many_of (MvPolynomial.support_map_subset f p)]
  exact sum_le_sum fun i _ => by rw [MvPolynomial.coeff_map]; exact h _

/-- A derivative multiplies the length by at most the degree. -/
theorem multi_pderiv (i : ι) (p : MvPolynomial ι R) {k : ℕ} (hk : p.totalDegree ≤ k) :
    N.many (MvPolynomial.pderiv i p) ≤ k * N.many p := by
  conv_lhs => rw [p.as_sum,map_sum]
  refine (N.many_sum _ _).trans ?_
  rw [many,mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [MvPolynomial.pderiv_monomial]
  refine (N.many_monomial _ _).trans ((N.mul _ _).trans ?_)
  rw [mul_comm]
  refine Nat.mul_le_mul_right _ ((N.nat _).trans (le_trans ?_ hk))
  refine le_trans ?_ (MvPolynomial.le_totalDegree hj)
  by_cases h : i ∈ j.support
  · exact single_le_sum (f := fun i => j i) (fun _ _ => Nat.zero_le _) h
  · rw [Finsupp.notMem_support_iff.mp h]; exact Nat.zero_le _

end Len
end ContactProofs.PaperA
