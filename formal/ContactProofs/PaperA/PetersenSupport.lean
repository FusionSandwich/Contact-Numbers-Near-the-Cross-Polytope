/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.PetersenPositive

/-! # The four-coordinate support test for nonnegative columns -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA.Petersen

open Matrix

def supp (h : V → ℝ) := univ.filter fun i => 0 < h i

theorem mem_supp {h : V → ℝ} {i : V} : i ∈ supp h ↔ 0 < h i := by simp [supp]

theorem support_sum {h : V → ℝ} (hn : ∀ i, 0 ≤ h i) :
    ∑ i ∈ supp h, h i = ∑ i, h i := by
  refine sum_subset (subset_univ _) fun i _ hi => ?_
  exact (le_of_not_gt (mt mem_supp.mpr hi)).antisymm (hn i)

theorem support_test {h : V → ℝ} (hr : h ∈ M.mulVecLin.range)
    (hn : ∀ i, 0 ≤ h i) (hne : h ≠ 0) :
    4 ≤ (supp h).card ∧ ((supp h).card ≤ 4 →
      ∀ i ∈ supp h, ∀ j ∈ supp h, adjacent i j = false) := by
  rw [image] at hr
  obtain ⟨z,hz⟩ := hr
  change stars z = h at hz
  subst h
  let S := supp (stars z)
  let t := ∑ a, z a
  have ht : 0 < t := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    change stars z i ≠ 0 at hi
    exact lt_of_lt_of_le (lt_of_le_of_ne (hn i) (Ne.symm hi)) (upper hn i)
  have hb : ∀ i ∈ S, stars z i ≤ t := fun i _ => upper hn i
  have he : (∑ i ∈ S, stars z i) = 4*t := (support_sum hn).trans (mass z)
  have ha := sum_le_sum hb
  rw [he,sum_const,nsmul_eq_mul] at ha
  have hk : 4 ≤ S.card := by
    have := le_of_mul_le_mul_right ha ht
    exact_mod_cast this
  refine ⟨hk,?_⟩
  intro hs i hi j hj
  have hc : S.card = 4 := le_antisymm hs hk
  have hh : (∑ k ∈ S, stars z k) = ∑ _k ∈ S, t := by
    rw [he,sum_const,nsmul_eq_mul,hc]
    norm_num
  have hv := (sum_eq_sum_iff_of_le hb).mp hh i hi
  cases ha' : adjacent i j with
  | false => rfl
  | true => exact ((mem_supp.mp hj).ne' (saturated hn hv ha')).elim

/-- With at most two eliminated components and at most two endpoints
per component, four affected vertices must include an adjacent pair. -/
theorem no_affected {h : V → ℝ} (hr : h ∈ M.mulVecLin.range)
    (hn : ∀ i, 0 ≤ h i) (hsmall : (supp h).card ≤ 4)
    (ht : (supp h).card = 4 →
      ∃ i ∈ supp h, ∃ j ∈ supp h, adjacent i j = true) : h = 0 := by
  by_contra he
  obtain ⟨hl,ha⟩ := support_test hr hn he
  obtain ⟨i,hi,j,hj,hij⟩ := ht (le_antisymm hsmall hl)
  rw [ha hsmall i hi j hj] at hij
  contradiction

#print axioms support_test
#print axioms no_affected

end ContactProofs.PaperA.Petersen
