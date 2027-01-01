/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Missing
import ContactProofs.PaperA.V6Witnesses
import ContactProofs.PaperA.V6TerminalData

/-! Terminal algebra and conditional V6 assembly.

The d9/d10 finite enumeration coverage and geometric reduction are still
external mathematical evidence. No unconditional upper bound is added.
All hypotheses that require a proof outside Lean are ordinary Prop premises.
-/
open Classical
noncomputable section
namespace ContactProofs.PaperA.V6

/-! Terminal d10 incidence argument. The variables are:
s = special classes, x = centres used by the restored maximum vertex,
y = promoted points. Count promoted incidences on ordinary lines by points
and by lines. Each ordinary line needs 3−x promoted points. -/
theorem d10_attachment_forced {s x y : ℕ}
    (hs : s ≤ 2) (hx : x ≤ s) (hy : y ≤ 5-x)
    (hc : (4-s)*y = 3*(4-s)*(3-x)) :
    s = 2 ∧ x = 2 ∧ y = 3 := by
  interval_cases s <;> interval_cases x <;> omega

/-- Deleting the restored vertex loses zero triangles, whereas deleting an
ordinary maximum-degree line loses a positive number. Their children cannot
have equal triangle counts. The graph-theoretic premises remain explicit. -/
theorem d10_triangle_difference {T r : ℕ} (hr : 0 < r) (hrT : r ≤ T) :
    T - 0 ≠ T - r := by omega

/-! d9 rank-one Schur complement. Work with rational polynomial identities,
avoiding any numerical approximation to sqrt(2) or sqrt(3). -/
theorem reciprocal_square {u a k : ℝ} (hu : 0 < u)
    (ha : a*u = 1) (hk : k*u^2 = 1) : a^2 = k := by
  have h : (a^2-k)*u^2 = 0 := by
    calc
      _ = (a*u)^2-k*u^2 := by ring
      _ = 0 := by rw [ha,hk]; norm_num
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (pow_ne_zero 2 hu.ne'))

theorem coefficient_positive {a u c : ℝ} (hu : 0 < u) (h : 1+c*u = a*u) :
    0 < a-c := by
  by_contra! hneg
  have hmul := mul_nonpos_of_nonpos_of_nonneg hneg hu.le
  nlinarith

/-- The ordinary and special line coordinates of the Schur rank-one factor
cannot both make the projected right-hand side proportional. -/
theorem d9_mixed_lines_impossible {u v a : ℝ}
    (hu : 0 < u) (hv : 0 < v) (h2 : 2*u^2 = 1) (h3 : 3*v^2 = 1)
    (ho : 1+3*u = a*u) (hs : 1+4*v = a*v) : False := by
  have h1 : (a-3)^2 = 2 := reciprocal_square hu (by nlinarith only [ho]) h2
  have h2' : (a-4)^2 = 3 := reciprocal_square hv (by nlinarith only [hs]) h3
  have hp : 0 < a-4 := coefficient_positive hv hs
  nlinarith only [h1,h2',hp]

/-- The all-ordinary case requires zero total y; identity pivots instead
give 10−a^2<0. The Euclidean feature factorization and rank-one Schur
reduction supplying these hypotheses are not kernel-formalized here. -/
theorem d9_isolate_impossible {u a : ℝ}
    (hu : 0 < u) (h2 : 2*u^2 = 1) (ho : 1+3*u = a*u)
    (hzero : 10-a^2 = 0) : False := by
  have h1 : (a-3)^2 = 2 := reciprocal_square hu (by nlinarith only [ho]) h2
  have hp : 0 < a-3 := coefficient_positive hu ho
  have hbig : 4 < a := by
    by_contra! hsmall
    have hmul := mul_nonneg hp.le (show 0 ≤ 4-a by linarith)
    nlinarith only [h1,hsmall,hmul]
  nlinarith only [sq_nonneg (a-4),hbig,hzero]

/-! Exact-value conversion. The independent lower witnesses are imported.
Upper certificates refer to ALL separated configurations, not just those
with a prescribed cross-polytope. Their coverage is an explicit premise. -/
def NineUpper : Prop :=
  ∀ X : Finset (E 9), X.card = 22 → Separated X → 49 ≤ noncontacts X

def TenUpper : Prop :=
  ∀ X : Finset (E 10), X.card = 24 → Separated X → 54 ≤ noncontacts X

theorem exact9_of_upper (h : NineUpper) : IsMaxContacts 9 22 182 := by
  refine ⟨lower9, ?_⟩
  rintro _ ⟨X,hn,hX,rfl⟩
  have hb := h X hn hX
  rw [noncontacts,hn,show (22 : ℕ).choose 2 = 231 by decide] at hb
  omega

theorem exact10_of_upper (h : TenUpper) : IsMaxContacts 10 24 222 := by
  refine ⟨lower10, ?_⟩
  rintro _ ⟨X,hn,hX,rfl⟩
  have hb := h X hn hX
  rw [noncontacts,hn,show (24 : ℕ).choose 2 = 276 by decide] at hb
  omega

/-- Existing OddSquare means d+1 is an odd square larger than one. -/
theorem oddSquare_equiv (d : ℕ) : Values.OddSquare d ↔
    ∃ m : ℕ, 1 ≤ m ∧ d+1 = (2*m+1)^2 := by
  constructor
  · rintro ⟨m, hm, h⟩
    exact ⟨m,hm,by nlinarith only [h]⟩
  · rintro ⟨m, hm, h⟩
    exact ⟨m,hm,by nlinarith only [h]⟩

theorem oddSquare_four_dvd {d : ℕ} (h : Values.OddSquare d) : 4 ∣ d := by
  obtain ⟨m,_,hm⟩ := h
  exact ⟨m*(m+1),by simpa [Nat.mul_assoc] using hm⟩

theorem noOddSquare9 : ¬ Values.OddSquare 9 := by
  intro h
  have hd := oddSquare_four_dvd h
  norm_num at hd

theorem noOddSquare10 : ¬ Values.OddSquare 10 := by
  intro h
  have hd := oddSquare_four_dvd h
  norm_num at hd

theorem noOddSquare11 : ¬ Values.OddSquare 11 := by
  intro h
  have hd := oddSquare_four_dvd h
  norm_num at hd

def fourFormula (d : ℕ) : ℕ :=
  2*d^2+2*d+2+(if Values.OddSquare d then 4 else 0)

def fourValue (d : ℕ) : ℕ :=
  if d = 1 then 5 else if d = 2 then 14 else if d = 3 then 25
  else if d = 4 then 42 else if d = 5 then 64 else if d = 6 then 89
  else if d = 7 then 117 else if d = 8 then 150 else fourFormula d

def threeFormula (d : ℕ) : ℕ :=
  2*d^2+d+1+(if Values.OddSquare d then 2 else 0)

def threeValue (d : ℕ) : ℕ :=
  if d = 1 then 4 else if d = 2 then 12 else if d = 3 then 21
  else if d = 4 then 37 else if d = 5 then 57 else threeFormula d

theorem fourValue_large {d : ℕ} (hd : 9 ≤ d) : fourValue d = fourFormula d := by
  simp [fourValue,show d ≠ 1 by omega,show d ≠ 2 by omega,show d ≠ 3 by omega,
    show d ≠ 4 by omega,show d ≠ 5 by omega,show d ≠ 6 by omega,
    show d ≠ 7 by omega,show d ≠ 8 by omega]

theorem threeValue_large {d : ℕ} (hd : 6 ≤ d) : threeValue d = threeFormula d := by
  simp [threeValue,show d ≠ 1 by omega,show d ≠ 2 by omega,show d ≠ 3 by omega,
    show d ≠ 4 by omega,show d ≠ 5 by omega]

theorem fourFormula9 : fourFormula 9 = 182 := by norm_num [fourFormula,noOddSquare9]
theorem fourFormula10 : fourFormula 10 = 222 := by norm_num [fourFormula,noOddSquare10]
theorem fourFormula11 : fourFormula 11 = 266 := by norm_num [fourFormula,noOddSquare11]

/-- Convert between pair totals and the common noncontact target. -/
theorem four_choose (d : ℕ) : (2*d+4).choose 2 = 2*d^2+7*d+6 := by
  rw [Nat.choose_two_right]
  have h : 2*d+4-1 = 2*d+3 := by omega
  rw [h]
  have he : (2*d+4)*(2*d+3) = 2*(2*d^2+7*d+6) := by ring
  rw [he]
  omega

theorem four_formula_budget (d : ℕ) :
    (2*d+4).choose 2 = fourFormula d + (5*d+4-(if Values.OddSquare d then 4 else 0)) := by
  rw [four_choose, fourFormula]
  by_cases h : Values.OddSquare d <;> simp only [h, if_true, if_false] <;> omega

/-- External source groups are not declared as axioms. In particular,
historical d4–6 generator replay, the d9/10 fresh complete enumeration,
d11–26 integration, and d≥27 high proof still need their own Lean proofs. -/
def FourLow : Prop :=
  ∀ d : ℕ, 1 ≤ d → d ≤ 8 → IsMaxContacts d (2*d+4) (fourValue d)

def FourMid : Prop :=
  ∀ d : ℕ, 11 ≤ d → d ≤ 26 → IsMaxContacts d (2*d+4) (fourFormula d)

def FourHigh : Prop :=
  ∀ d : ℕ, 27 ≤ d → IsMaxContacts d (2*d+4) (fourFormula d)

def AllFour : Prop :=
  ∀ d : ℕ, 1 ≤ d → IsMaxContacts d (2*d+4) (fourValue d)

theorem all_four_of_sources (lo : FourLow) (h9 : NineUpper) (h10 : TenUpper)
    (mid : FourMid) (hi : FourHigh) : AllFour := by
  intro d hd
  by_cases hsmall : d ≤ 8
  · exact lo d hd hsmall
  rw [fourValue_large (by omega)]
  by_cases h : d = 9
  · subst d
    rw [fourFormula9]
    exact exact9_of_upper h9
  by_cases h' : d = 10
  · subst d
    rw [fourFormula10]
    exact exact10_of_upper h10
  by_cases hm : d ≤ 26
  · exact mid d (by omega) hm
  · exact hi d (by omega)

def ThreeLow : Prop :=
  ∀ d : ℕ, 1 ≤ d → d ≤ 5 → IsMaxContacts d (2*d+3) (threeValue d)
def ThreeHigh : Prop :=
  ∀ d : ℕ, 6 ≤ d → IsMaxContacts d (2*d+3) (threeFormula d)

def AllThree : Prop :=
  ∀ d : ℕ, 1 ≤ d → IsMaxContacts d (2*d+3) (threeValue d)

theorem all_three_of_sources (lo : ThreeLow) (hi : ThreeHigh) : AllThree := by
  intro d hd
  by_cases hs : d ≤ 5
  · exact lo d hd hs
  rw [threeValue_large (by omega)]
  exact hi d (by omega)

#print axioms d10_attachment_forced
#print axioms d9_mixed_lines_impossible
#print axioms d9_isolate_impossible
#print axioms exact9_of_upper
#print axioms exact10_of_upper
#print axioms oddSquare_equiv
#print axioms four_formula_budget
#print axioms all_four_of_sources
#print axioms all_three_of_sources
end ContactProofs.PaperA.V6
