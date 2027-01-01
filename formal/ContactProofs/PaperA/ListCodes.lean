/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Threshold

/-! # The finite set of type indices in Theorem `th:list` -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d k : ℕ}

/-- Permitted Hamming distances. In the integral case only equality is permitted. -/
def CapIndex (d k : ℕ) : Prop :=
  k ≤ d ∧ threshold d ≤ k ∧ (Values.OddSquare d → threshold d = k)

/-- The hybrid has index zero. All positive indices here denote cap pairs. -/
def coreIndices (d : ℕ) : Finset ℕ :=
  if Values.OddSquare d then {⌊threshold d⌋₊} else insert 0 (Ioc ⌊threshold d⌋₊ d)

/-- The additional index d+1 is reserved for the exceptional set. -/
def typeIndices (d : ℕ) : Finset ℕ :=
  if d = 5 then insert (d+1) (coreIndices d) else coreIndices d

theorem CapIndex.pos (hk : CapIndex d k) (hd : 1 ≤ d) : 0 < k := by
  exact_mod_cast (threshold_pos hd).trans_le hk.2.1

theorem CapIndex.strict (hk : CapIndex d k) (hd : 1 ≤ d)
    (ho : ¬ Values.OddSquare d) : threshold d < k :=
  hk.2.1.lt_of_ne fun he => ho (oddSquare_of_threshold hd he)

theorem integral_index (hd : 1 ≤ d) (ho : Values.OddSquare d) :
    threshold d = (⌊threshold d⌋₊ : ℝ) ∧ ⌊threshold d⌋₊ ≤ d := by
  obtain ⟨m,hm⟩ := (threshold_integral hd).mpr ho
  have hle : (m : ℝ) ≤ d := by linarith [threshold_lt_half hd]
  rw [hm,Nat.floor_natCast]
  exact ⟨rfl,by exact_mod_cast hle⟩

theorem mem_coreIndices (hd : 5 ≤ d) :
    k ∈ coreIndices d ↔ CapIndex d k ∨ k = 0 ∧ ¬ Values.OddSquare d := by
  have hd1 : 1 ≤ d := by omega
  by_cases ho : Values.OddSquare d
  · obtain ⟨he,hle⟩ := integral_index hd1 ho
    rw [coreIndices,if_pos ho,mem_singleton]
    constructor
    · rintro rfl
      exact Or.inl ⟨hle,he.le,fun _ => he⟩
    · rintro (hc | ⟨_,hn⟩)
      · exact_mod_cast (hc.2.2 ho).symm.trans he
      · exact (hn ho).elim
  · rw [coreIndices,if_neg ho,mem_insert,mem_Ioc]
    constructor
    · rintro (rfl | ⟨hl,hu⟩)
      · exact Or.inr ⟨rfl,ho⟩
      have hm : (⌊threshold d⌋₊ : ℝ) + 1 ≤ k := by
        exact_mod_cast Nat.succ_le_of_lt hl
      exact Or.inl ⟨hu,((Nat.lt_floor_add_one _).trans_le hm).le,fun h => (ho h).elim⟩
    · rintro (hc | ⟨he,_⟩)
      · have h := (Nat.floor_le (threshold_pos hd1).le).trans_lt (hc.strict hd1 ho)
        exact Or.inr ⟨by exact_mod_cast h,hc.1⟩
      · exact Or.inl he

theorem mem_typeIndices (hd : 5 ≤ d) :
    k ∈ typeIndices d ↔
      (CapIndex d k ∨ k = 0 ∧ ¬ Values.OddSquare d) ∨ k = d+1 ∧ d = 5 := by
  rw [← mem_coreIndices hd,typeIndices]
  by_cases h : d = 5
  · rw [if_pos h,mem_insert]
    tauto
  · rw [if_neg h]
    tauto

theorem five_nonintegral : ¬ Values.OddSquare 5 := by
  rintro ⟨m,hm,he⟩
  nlinarith

theorem floor_five : ⌊threshold 5⌋₊ = 1 := by
  have h : threshold 5 < 2 := by
    rw [threshold_eq]
    have hr := root_sq 5
    have hp := root_gt_one (show 1 ≤ 5 by decide)
    norm_num at hr ⊢
    nlinarith
  have hl := (threshold_floor (show 5 ≤ 5 by decide) five_nonintegral).1
  have hu : (⌊threshold 5⌋₊ : ℝ) < 2 := (Nat.floor_le (threshold_pos (show 1 ≤ 5 by decide)).le).trans_lt h
  have hu' : ⌊threshold 5⌋₊ < 2 := by exact_mod_cast hu
  omega

/-- The counts in all three clauses of the classification theorem. -/
theorem type_count (hd : 5 ≤ d) :
    (typeIndices d).card = if Values.OddSquare d then 1
      else d - ⌊threshold d⌋₊ + 1 + (if d = 5 then 1 else 0) := by
  have hn : d+1 ∉ coreIndices d := by
    intro h
    rcases (mem_coreIndices hd).mp h with h | ⟨h,_⟩
    · exact (Nat.not_succ_le_self d) h.1
    · omega
  have hbase : (coreIndices d).card = if Values.OddSquare d then 1
      else d - ⌊threshold d⌋₊ + 1 := by
    unfold coreIndices
    split
    · exact card_singleton _
    · rw [card_insert_of_notMem (by simp),Nat.card_Ioc]
  unfold typeIndices
  by_cases h : d = 5
  · subst d
    rw [if_pos rfl,card_insert_of_notMem hn,hbase,if_neg five_nonintegral,
      if_neg five_nonintegral,if_pos rfl]
  · rw [if_neg h,hbase,if_neg h,add_zero]

theorem type_count_five : (typeIndices 5).card = 6 := by
  rw [type_count (by decide),if_neg five_nonintegral,floor_five,if_pos rfl]

#print axioms mem_typeIndices
#print axioms type_count
#print axioms type_count_five

end ContactProofs.PaperA
