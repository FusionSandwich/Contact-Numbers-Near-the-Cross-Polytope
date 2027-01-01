/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.LengthGap
import ContactProofs.PaperA.ModelStrain
import ContactProofs.PaperA.SoftField
import ContactProofs.PaperA.TableRows

/-! # Theorem `th:conditioning`

The gap above the contact length and explicit lower bounds for the least positive singular value,
for every maximizer at `2d+2` points (`d ≥ 5`) and at `2d+3` points (`d = 5` or `d ≥ 8`). -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA
open FiveConstant

variable {d k l : ℕ} {X Y : Finset (E d)} {x y z : E d}

theorem extended_strain : EnergyBound extended 32 := by
  refine table_bound (D := lcms) (R := ![left0,left1,left2,left3,left4,left5,left6,left7,left8,
    left9,left10,left11,left12]) (C := ![rest0,rest1,rest2,rest3,rest4,rest5,rest6,rest7,rest8,
    rest9,rest10,rest11,rest12]) (c := norm13) Function.injective_id ?_ (by decide +kernel)
  intro i
  fin_cases i
  exacts [norms0,norms1,norms2,norms3,norms4,norms5,norms6,norms7,norms8,norms9,norms10,norms11,
    norms12]

theorem exceptional_strain : EnergyBound exceptional 32 := by
  refine table_bound (D := lcms12) (R := ![left12_0,left12_1,left12_2,left12_3,left12_4,left12_5,
    left12_6,left12_7,left12_8,left12_9,left12_10,left12_11]) (C := ![rest12_0,rest12_1,rest12_2,
    rest12_3,rest12_4,rest12_5,rest12_6,rest12_7,rest12_8,rest12_9,rest12_10,rest12_11])
    (c := norm12) (Fin.castSucc_injective 12) ?_ (by decide +kernel)
  intro i
  fin_cases i
  exacts [row12_0,row12_1,row12_2,row12_3,row12_4,row12_5,row12_6,row12_7,row12_8,row12_9,
    row12_10,row12_11]

/-- Every labelling of `X` has least positive singular value at least `β`. -/
def AllConditioned (X : Finset (E d)) (β : ℝ) : Prop := ∀ (n : ℕ) (p : Fin n → E d),
  Function.Injective p → univ.image p = X → Conditioned p β

/-- Every labelling of `X` has a positive singular value at most `β`. -/
def SomeSingular (X : Finset (E d)) (β : ℝ) : Prop := ∀ (n : ℕ) (p : Fin n → E d),
  Function.Injective p → univ.image p = X →
    ∃ z ∈ (LinearMap.ker (edgeMap p))ᗮ, z ≠ 0 ∧ ‖edgeMap p z‖ ≤ β*‖z‖

theorem sep_label {n : ℕ} {p : Fin n → E d} (hs : Separated X) (hp : Function.Injective p)
    (h : univ.image p = X) : SepL p := by
  intro i j hij
  refine hs ?_ ?_ fun h1 => hij (hp h1)
  all_goals rw [mem_coe,← h]; exact mem_image_of_mem p (mem_univ _)

theorem EnergyBound.quarters (h : EnergyBound X 32) (hs : Separated X) : AllConditioned X (1/4) := by
  rintro n p hp rfl
  exact h.conditioned (sep_label hs hp rfl) (by norm_num) (by norm_num)

theorem EnergyBound.roots (h : EnergyBound X (200*d)) (hd : 1 ≤ d) (hs : Separated X) :
    AllConditioned X (1/(10*Real.sqrt d)) := by
  rintro n p hp rfl
  exact h.beta hd (sep_label hs hp rfl)

theorem Soft.some (h : Soft X (25/(2*d)) (1/3)) (hd : 1 ≤ d) (hs : Separated X) (hr : Rigid X) :
    SomeSingular X (10/Real.sqrt d) := by
  rintro n p hp rfl
  obtain ⟨z,h1,h2,h3⟩ := h.singular (sep_label hs hp rfl) hr (by norm_num)
  refine ⟨z,h1,h2,le_of_sq_le_sq ?_ (by positivity)⟩
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  refine h3.trans ?_
  rw [mul_pow,div_pow,Real.sq_sqrt hdR.le]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [show 2*(25/(2*(d:ℝ)))/(1/3) = 75/d by field_simp; norm_num]
  gcongr; norm_num

theorem five_core_free {X : Finset (E 5)} (hn : X.card = 13) (hX : Separated X)
    (hc : contacts X = 57) : ¬ ContainsCross X := by
  rintro ⟨f,hf⟩
  have ho : ¬ Values.OddSquare 5 := by
    rintro ⟨m,hm,h⟩
    nlinarith
  have he : noncontacts X = 21 := by
    rw [noncontacts,hn,hc]; decide
  have h : noncontacts X = (3+1)*5+(3-1) :=
    (many_survivors (j := 3) (by decide) hn hX ho f hf (by omega)).1
  omega

/-- The three cases of Theorem `th:conditioning`: all additions are caps, there is a companion, or
the configuration is exceptional. -/
def Quantitative (X : Finset (E d)) : Prop :=
  (∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y ≠ 1 → 1 + 1/(100*capRoot d^3) ≤ dist x y) ∧
  ((∃ C : Finset (E d), (∀ q ∈ C, ∃ s, q = cap s) ∧ Congruent (cross d ∪ C) X ∧
      AllConditioned X (1/4)) ∨
    (∃ (C : Finset (E d)) (e : Fin d), (∀ q ∈ C, ∃ s, q = cap s) ∧
      Congruent (insert (hybrid e ⌊threshold d⌋₊) (cross d ∪ C)) X ∧
      AllConditioned X (1/(10*Real.sqrt d)) ∧ SomeSingular X (10/Real.sqrt d)) ∨
    (d = 5 ∧ ¬ ContainsCross X ∧ AllConditioned X (1/4)))

theorem HasType.quantitative (hd : 5 ≤ d) (h : HasType k X) (hs : Separated X) :
    Quantitative X := by
  have hd1 : 1 ≤ d := by omega
  have hr := h.rigid hd
  rcases h with ⟨x,y,hp,hc⟩ | ⟨_,h5,he⟩
  · refine ⟨((hp.gap hd).congruent hc).length hd,?_⟩
    have hb := (hp.strain_bound hd).congruent hc
    rcases hp with ⟨_,s,t,_,rfl,rfl⟩ | ⟨_,ho,e,s,he,hk,rfl,rfl⟩
    · refine Or.inl ⟨{cap s,cap t},by simp,?_,
        (((two_caps_bound (by omega) s t).congruent hc).mono (by norm_num)).quarters hs⟩
      have h1 : cross d ∪ {cap s,cap t} = completion (cap s) (cap t) := by
        ext w; simp only [completion,mem_union,mem_insert,mem_singleton]; tauto
      rwa [h1]
    · have hw := floor_window hd ho
      have h1 : completion (cap s) (hybrid e s.card) = insert (hybrid e s.card) (cross d ∪ {cap s}) := by
        ext w; simp only [completion,mem_union,mem_insert,mem_singleton]; tauto
      have h2 := (companion_soft hd e s he (by rw [hk]; exact hw) (C := {cap s}) (by simp)
        (by simp only [mem_singleton,forall_eq]; exact ⟨s,he,rfl,rfl⟩)
        (X := completion (cap s) (hybrid e s.card))
        (fun w hw => by simp [completion,hw]) (by simp [completion]) h1.subset).congruent hc
      refine Or.inr (Or.inl ⟨{cap s},e,by simp,?_,hb.roots hd1 hs,h2.some hd1 hs hr⟩)
      rw [← hk,← h1]; exact hc
  · subst d
    refine ⟨((table_gap _).congruent he).length hd,Or.inr (Or.inr ⟨rfl,?_,
      (exceptional_strain.congruent he).quarters hs⟩)⟩
    exact ExceptionalCopy.no_core ⟨rfl,he⟩

theorem HasTriple.quantitative (hd : 8 ≤ d) (h : HasTriple l X) (hs : Separated X) :
    Quantitative X := by
  have hd1 : 1 ≤ d := by omega
  have hd5 : 5 ≤ d := by omega
  obtain ⟨x,y,z,hp,hc⟩ := h
  have hr := (hp.rigid hd5).congruent hc
  refine ⟨((hp.gap (by omega)).congruent hc).length hd5,?_⟩
  have hb := (hp.strain_bound hd5).congruent hc
  rcases hp with ⟨_,_,s,t,u,rfl,rfl,rfl,_⟩ | ⟨ho,_,e,s,t,he,hf,hks,hkt,_,rfl,rfl,rfl⟩
  · refine Or.inl ⟨{cap s,cap t,cap u},by simp,?_,
      (((three_caps_bound (by omega) s t u).congruent hc).mono (by norm_num)).quarters hs⟩
    have h1 : cross d ∪ {cap s,cap t,cap u} = triple (cap s) (cap t) (cap u) := by
      ext w; simp only [triple,completion,mem_union,mem_insert,mem_singleton]; tauto
    rwa [h1]
  · have hw := floor_window hd5 ho
    rw [← hks] at hw hkt hc ⊢
    have h1 : triple (cap s) (cap t) (hybrid e s.card) =
        insert (hybrid e s.card) (cross d ∪ {cap s,cap t}) := by
      ext w; simp only [triple,completion,mem_union,mem_insert,mem_singleton]; tauto
    have h2 := (companion_soft hd5 e s he hw (C := {cap s,cap t}) card_le_two
      (by
        intro q hq
        rcases mem_insert.mp hq with rfl | hq
        · exact ⟨s,he,rfl,rfl⟩
        · exact ⟨t,hf,hkt,mem_singleton.mp hq⟩)
      (X := triple (cap s) (cap t) (hybrid e s.card))
      (fun w hw => by simp [triple,completion,hw]) (by simp [triple]) h1.subset).congruent hc
    refine Or.inr (Or.inl ⟨{cap s,cap t},e,by simp,?_,hb.roots hd1 hs,
      h2.some hd1 hs hr⟩)
    rw [← h1]; exact hc

/-- Theorem `th:conditioning`. -/
theorem conditioning :
    (∀ d, 5 ≤ d → ∀ X : Finset (E d), MaximizesTwo X → Quantitative X) ∧
    (∀ d, d = 5 ∨ 8 ≤ d → ∀ X : Finset (E d), MaximizesThree X → Quantitative X) := by
  refine ⟨fun d hd X h => ?_,fun d hd X h => ?_⟩
  · obtain ⟨k,hk⟩ := list_exhaustive hd ((maximizesTwo_iff hd).mp h)
    exact hk.quantitative hd h.2.1
  · rcases hd with rfl | hd
    · have hs := h.2.1
      have h57 : contacts X = 57 := by
        exact h.2.2.unique five_thirteen
      have he := five_unique.mp ⟨h.1,hs,h57⟩
      refine ⟨((table_gap _).congruent he).length le_rfl,Or.inr (Or.inr ⟨rfl,?_,
        (extended_strain.congruent he).quarters hs⟩)⟩
      exact five_core_free h.1 hs h57
    · obtain ⟨l,hl⟩ := triple_exhaustive hd ((maximizesThree_iff hd).mp h)
      exact hl.quantitative hd h.2.1

#print axioms conditioning
end ContactProofs.PaperA
