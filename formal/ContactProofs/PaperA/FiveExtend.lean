/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Exceptional
import ContactProofs.PaperA.RateIsometry

/-! # The points with seven contacts to the exception

Section `sec:thirteenfive`: label the four tetrahedral points and the six poles by the pairs of
five symbols. The squared-distance excess of a new point over these ten points is a pair sum.
If the new point gains seven contacts, one symbol carries all of it, and up to a symmetry of the
exception the point is the last row of the table. -/

open Finset
namespace ContactProofs.PaperA
namespace FiveExtend

def one : Fin 12 → Fin 5 := ![0,2,0,1,0,1,0,1,2,3,0,0]
def two : Fin 12 → Fin 5 := ![1,3,2,3,3,2,4,4,4,4,0,0]

noncomputable section Values

/-- Excess of the squared distance from `site v` to the twelve points. -/
def ex (v : Fin 5 → ℝ) (i : Fin 13) : ℝ := (∑ k, (v k - (exceptionRows i k : ℝ)/10)^2)/2 - 1

theorem ex_eq (v : Fin 5 → ℝ) (i : Fin 13) : dist (site v) (exceptionPoint i)^2 = 1 + ex v i := by
  rw [exceptionPoint,site_dist_sq,ex]; ring

/-- The five numbers whose pair sums are the excesses. -/
def val (v : Fin 5 → ℝ) : Fin 5 → ℝ :=
  let q := (v 0^2+v 1^2+v 2^2+v 3^2+v 4^2)/4 - 1/4
  ![q + (-v 0 - v 1 - v 2)/2, q + (-v 0 + v 1 + v 2)/2, q + (v 0 - v 1 + v 2)/2,
    q + (v 0 + v 1 - v 2)/2, q - v 3/2 - v 4 + 1/2]

theorem pair_sum (v : Fin 5 → ℝ) (i : Fin 12) (hi : i.val < 10) :
    ex v i.castSucc = val v (one i) + val v (two i) := by
  fin_cases i <;> first
    | (exfalso; revert hi; decide)
    | (simp [ex,val,one,two,exceptionRows,Fin.sum_univ_succ]; ring)

theorem poles_sum (v : Fin 5 → ℝ) : ex v 10 + ex v 11 = 4/5*(∑ k, val v k) - 2/5 := by
  simp [ex,val,exceptionRows,Fin.sum_univ_succ]; ring

theorem poles_diff (v : Fin 5 → ℝ) : (ex v 10 - ex v 11)^2 =
    16/25*(∑ k, val v k)^2 + 64/25*(∑ k, val v k) + 64/25 - 16/5*(∑ k, val v k^2) := by
  simp [ex,val,exceptionRows,Fin.sum_univ_succ]; ring

end Values

set_option maxRecDepth 100000 in
theorem two_far : ∀ S : Fin 4096, 7 ≤ (univ.filter fun i : Fin 12 => S.val.testBit i).card →
    (∃ i j : Fin 12, S.val.testBit i ∧ S.val.testBit j ∧ i.val < 10 ∧ j.val < 10 ∧
      one i ≠ one j ∧ one i ≠ two j ∧ two i ≠ one j ∧ two i ≠ two j) ∧
    (S.val.testBit 10 ∨ S.val.testBit 11 ∨
      ∀ s : Fin 5, ∃ i : Fin 12, i.val < 10 ∧ S.val.testBit i ∧ (one i = s ∨ two i = s)) := by
  decide +kernel

theorem pick : ∀ p q : Fin 5, p ≠ q → ∃ i : Fin 12, i.val < 10 ∧
    (one i = p ∧ two i = q ∨ one i = q ∧ two i = p) := by decide

theorem apart : ∀ i : Fin 12, i.val < 10 → one i ≠ two i := by decide

theorem last : ∀ p q r s : Fin 5, p ≠ q → r ≠ s → p ≠ r → p ≠ s → q ≠ r → q ≠ s →
    ∃ t, ∀ k, k ≠ t → k = p ∨ k = q ∨ k = r ∨ k = s := by
  decide +kernel

/-- The symmetry of the exception that moves the symbol `s` to the last one, possibly with the
two further points exchanged. -/
def move (s : Fin 5) (c : Bool) : Fin 12 → Fin 12 := fun i =>
  if h : i.val < 10 then
    (![![7,1,8,3,9,5,6,0,2,4], ![6,1,2,9,4,8,0,7,5,3], ![0,9,6,3,4,7,2,5,8,1],
      ![0,8,2,7,6,5,4,3,1,9], ![0,1,2,3,4,5,6,7,8,9]] : Fin 5 → Fin 10 → Fin 12) s ⟨i.val,h⟩
  else if c then (if i = 10 then 11 else 10) else i

theorem move_dist : ∀ s c i j, rawSq (move s c i).castSucc (move s c j).castSucc =
    rawSq i.castSucc j.castSucc := by decide +kernel

theorem move_bij : ∀ s c, Function.Bijective (move s c) := by
  intro s c
  refine Function.Injective.bijective_of_finite ?_
  revert s c
  decide +kernel

/-- Table of the last row, moved by the symmetry. -/
theorem move_last : ∀ s c (i : Fin 12), 2*rawSq 12 (move s c i).castSucc =
    if i.val < 10 then (if one i = s ∨ two i = s then 1000 else 400)
    else if (i = 11) = (c = true) then 400 else 720 := by decide +kernel

open Classical in
theorem values {v : Fin 5 → ℝ} (h0 : ∀ i : Fin 12, 0 ≤ ex v i.castSucc)
    (h7 : 7 ≤ (univ.filter fun i : Fin 12 => ex v i.castSucc = 0).card) :
    ∃ s c, ∀ i : Fin 12, 1 + ex v i.castSucc = (rawSq 12 (move s c i).castSucc : ℝ)/200 := by
  obtain ⟨S,hS⟩ : ∃ S : Fin 4096, ∀ i : Fin 12, S.val.testBit i = true ↔ ex v i.castSucc = 0 := by
    refine ⟨BitVec.toFin (BitVec.ofFnLE fun i : Fin 12 => decide (ex v i.castSucc = 0)),fun i => ?_⟩
    change (BitVec.ofFnLE _).toNat.testBit i = true ↔ _
    rw [BitVec.testBit_toNat,BitVec.getLsbD_ofFnLE]
    simp
  obtain ⟨⟨i,j,hi,hj,hi',hj',h1,h2,h3,h4⟩,h5⟩ := two_far S (by simpa only [hS] using h7)
  have hp (p q : Fin 5) (h : p ≠ q) : 0 ≤ val v p + val v q := by
    obtain ⟨k,hk,h | h⟩ := pick p q h
    · have := h0 k; rwa [pair_sum v k hk,h.1,h.2] at this
    · have := h0 k; rwa [pair_sum v k hk,h.1,h.2,add_comm] at this
  rw [hS,pair_sum v _ hi'] at hi
  rw [hS,pair_sum v _ hj'] at hj
  obtain ⟨s,hs⟩ := last _ _ _ _ (apart i hi') (apart j hj') h1 h2 h3 h4
  have hz (k : Fin 5) (hk : k ≠ s) : val v k = 0 := by
    have a1 := hp _ _ h1
    have a2 := hp _ _ h2
    have a3 := hp _ _ h3
    have a4 := hp _ _ h4
    rcases hs k hk with rfl | rfl | rfl | rfl <;> linarith
  have hsum : ∑ k, val v k = val v s := sum_eq_single s (fun k _ h => hz k h) (by simp)
  have hsq : ∑ k, val v k^2 = val v s^2 :=
    sum_eq_single s (fun k _ h => by rw [hz k h]; norm_num) (by simp)
  have e1 := poles_sum v
  have e2 := poles_diff v
  rw [hsum] at e1 e2
  rw [hsq] at e2
  have p1 : 0 ≤ ex v 10 := h0 10
  have p2 : 0 ≤ ex v 11 := h0 11
  have ht : 1/2 ≤ val v s := by linarith
  have fin (c : Bool) (hc : ex v (if c then 11 else 10) = 0) : val v s = 3/2 ∧
      ex v (if c then 10 else 11) = 4/5 := by
    have h : val v s = 3/2 := by
      have : (val v s - 3/2)*(val v s + 1/2) = 0 := by
        cases c
        · simp only [Bool.false_eq_true,if_false] at hc
          rw [hc] at e1 e2
          rw [show ex v 11 = 4/5*val v s - 2/5 by linarith] at e2
          linear_combination (25/80)*e2
        · simp only [if_true] at hc
          rw [hc] at e1 e2
          rw [show ex v 10 = 4/5*val v s - 2/5 by linarith] at e2
          linear_combination (25/80)*e2
      rcases mul_eq_zero.mp this with h | h <;> linarith
    refine ⟨h,?_⟩
    cases c <;> simp at hc ⊢ <;> rw [hc,h] at e1 <;> linarith
  obtain ⟨c,hc⟩ : ∃ c : Bool, ex v (if c then 11 else 10) = 0 := by
    rcases h5 with h | h | h
    · exact ⟨false,by simpa using (hS 10).mp h⟩
    · exact ⟨true,by simpa using (hS 11).mp h⟩
    · obtain ⟨k,hk,hk',h⟩ := h s
      rw [hS,pair_sum v k hk] at hk'
      have hn := apart k hk
      have : val v s = 0 := by
        rcases h with h | h
        · rw [h,hz (two k) fun h' => hn (h.trans h'.symm)] at hk'; linarith
        · rw [h,hz (one k) fun h' => hn (h'.trans h.symm)] at hk'; linarith
      linarith
  obtain ⟨g1,g2⟩ := fin c hc
  refine ⟨s,c,fun k => ?_⟩
  have h9 : (2:ℝ)*rawSq 12 (move s c k).castSucc = ((if k.val < 10 then
      (if one k = s ∨ two k = s then 1000 else 400)
      else if (k = 11) = (c = true) then 400 else 720 : ℤ) : ℝ) := by exact_mod_cast move_last s c k
  by_cases hk : k.val < 10
  · rw [if_pos hk] at h9
    rw [pair_sum v k hk]
    have hn := apart k hk
    by_cases h : one k = s ∨ two k = s
    · rw [if_pos h] at h9
      have : val v (one k) + val v (two k) = 3/2 := by
        rcases h with h | h
        · rw [h,hz (two k) fun h' => hn (h.trans h'.symm),g1]; norm_num
        · rw [h,hz (one k) fun h' => hn (h'.trans h.symm),g1]; norm_num
      push_cast at h9
      linarith
    · rw [if_neg h] at h9
      push Not at h
      rw [hz _ h.1,hz _ h.2]
      push_cast at h9
      linarith
  · rw [if_neg hk] at h9
    have h12 := k.isLt
    have : k = 10 ∨ k = 11 := by
      rcases (by omega : k.val = 10 ∨ k.val = 11) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases this with rfl | rfl <;> cases c <;> simp at h9 hc g2 ⊢ <;> linarith

end FiveExtend

open Classical

theorem label_injective : Function.Injective fun i : Fin 12 => exceptionPoint i.castSucc :=
  (image_packing (p := fun i : Fin 12 => exceptionPoint i.castSucc) (fun i j hij =>
    exception_sep _ _ ((Fin.castSucc_injective 12).ne hij))).1

theorem degree_label (v : Fin 5 → ℝ) : degree exceptional (site v) =
    (univ.filter fun i : Fin 12 => FiveExtend.ex v i.castSucc = 0).card := by
  have h : (exceptional.filter fun y => dist (site v) y = 1) =
      (univ.filter fun i : Fin 12 => FiveExtend.ex v i.castSucc = 0).image
        fun i : Fin 12 => exceptionPoint i.castSucc := by
    rw [exceptional,exceptionSet,filter_image]
    refine congrArg (Finset.image _) (filter_congr fun i _ => ?_)
    rw [contact_sq,FiveExtend.ex_eq]
    exact ⟨fun h => by linarith,fun h => by linarith⟩
  rw [degree,h,card_image_of_injective _ label_injective]

/-- Every separated point with seven contacts to the exception is the last row of the table, up
to a symmetry of the exception. -/
theorem seven_unique {x : E 5} (hx : ∀ y ∈ exceptional, 1 ≤ dist x y)
    (h7 : 7 ≤ degree exceptional x) :
    ∃ g : E 5 ≃ᵢ E 5, exceptional.image g = exceptional ∧ g x = exceptionPoint 12 := by
  obtain ⟨v,rfl⟩ := site_surjective x
  have hmem (i : Fin 12) : exceptionPoint i.castSucc ∈ exceptional :=
    mem_image_of_mem _ (mem_univ i)
  obtain ⟨s,c,h⟩ := FiveExtend.values (v := v) (fun i => by
      have := (sep_sq _ _).mp (hx _ (hmem i))
      rw [FiveExtend.ex_eq] at this
      linarith) (by
      exact h7.trans (le_of_eq (degree_label v)))
  have hb := FiveExtend.move_bij s c
  let q : Fin (12+1) → E 5 := Fin.snoc (fun i : Fin 12 => exceptionPoint i.castSucc) (site v)
  let p : Fin (12+1) → E 5 :=
    Fin.snoc (fun i : Fin 12 => exceptionPoint (FiveExtend.move s c i).castSucc) (exceptionPoint 12)
  have q1 (i : Fin 12) : q i.castSucc = exceptionPoint i.castSucc := Fin.snoc_castSucc ..
  have p1 (i : Fin 12) : p i.castSucc = exceptionPoint (FiveExtend.move s c i).castSucc :=
    Fin.snoc_castSucc ..
  have q2 : q (Fin.last 12) = site v := Fin.snoc_last ..
  have p2 : p (Fin.last 12) = exceptionPoint 12 := Fin.snoc_last ..
  have hd (i : Fin 12) : dist (exceptionPoint 12) (exceptionPoint (FiveExtend.move s c i).castSucc) =
      dist (site v) (exceptionPoint i.castSucc) := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg,exception_dist,FiveExtend.ex_eq,h i]
  obtain ⟨g,hg⟩ := isometry_of_dist (p := p) (q := q) fun i j => by
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [dist_self,dist_self]
    · rw [p1,p2,q1,q2]; exact hd j
    · rw [p1,p2,q1,q2,dist_comm,hd i,dist_comm]
    · rw [p1,p1,q1,q1,← sq_eq_sq₀ dist_nonneg dist_nonneg,exception_dist,exception_dist,
        FiveExtend.move_dist]
  have hgi (i : Fin 12) : g (exceptionPoint i.castSucc) =
      exceptionPoint (FiveExtend.move s c i).castSucc := by
    have := congrFun hg i.castSucc
    rw [Function.comp_apply,p1,q1] at this
    exact this.symm
  refine ⟨g,?_,by
    have := congrFun hg (Fin.last 12)
    rw [Function.comp_apply,p2,q2] at this
    exact this.symm⟩
  ext y
  constructor
  · intro hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨i,-,rfl⟩ := mem_image.mp hz
    rw [hgi]
    exact hmem _
  · intro hy
    obtain ⟨i,-,rfl⟩ := mem_image.mp hy
    obtain ⟨j,rfl⟩ := hb.2 i
    exact mem_image.mpr ⟨_,hmem j,hgi j⟩

#print axioms seven_unique
end ContactProofs.PaperA
