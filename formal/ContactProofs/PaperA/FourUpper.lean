/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FourRank

/-! # Dimensions 15 and 16 at `2d+4` points -/

open Classical Matrix Finset
noncomputable section
namespace ContactProofs.PaperA

variable {ι : Type} [Fintype ι] {r : ℕ} {T : Matrix ι ι ℝ}

namespace Table
verified l16 : floor 15 32 67 t15
verified l17 : floor 16 34 72 t16
verified l18 : floor 17 35 77 t17
verified l18' : floor 18 35 83 t18
end Table

/-- The lower bound for the edges in a table, for a matrix. -/
theorem Level.edges_table (h : Level r T) (hr : 5 ≤ r) {n e : ℕ} (hn : n ≤ r+27) (he : e ≤ Table.Cx r + r + 1)
    {t : Table.Tab} (hi : Table.Inv r t) (hf : Table.floor r n e t = true) (hc : Fintype.card ι ≤ n) :
    2*e ≤ ∑ i, deg T i := by
  obtain ⟨m,c,M,H,h1,h2,h3⟩ := h.state hr
  have := Table.floor_sound hr hn he hi hf h1 (h2.trans hc)
  omega

/-- When two deletions are too expensive, vertices of degree six are pairwise adjacent. -/
theorem high_adjacent (h : Level (r+2) T) (hr : 5 ≤ r) {n e : ℕ} (hn : n ≤ r+27)
    (he : e ≤ Table.Cx r + r + 1) {t : Table.Tab} (hi : Table.Inv r t) (hf : Table.floor r n e t = true)
    (hc : Fintype.card ι ≤ n+2) (hs : ∑ i, deg T i < 2*e+24) (v w : ι) (hne : v ≠ w)
    (hv : deg T v = 6) (hw : deg T w = 6) : T v w ≠ 0 := by
  intro h0
  obtain ⟨a1,a2,a3⟩ := h.erase_pair (by omega) hne h0
  have := a1.edges_table hr hn he hi hf (by omega)
  omega

theorem degree_six (h : Level (r+1) T) (hr : 5 ≤ r) {n e : ℕ} (hn : n ≤ r+27)
    (he : e ≤ Table.Cx r + r + 1) {t : Table.Tab} (hi : Table.Inv r t) (hf : Table.floor r n e t = true)
    (hc : Fintype.card ι ≤ n+1) (hs : ∑ i, deg T i < 2*e+14) (v : ι) : deg T v ≤ 6 := by
  obtain ⟨a1,a2,a3⟩ := h.erase (by omega) v
  have := a1.edges_table hr hn he hi hf (by omega)
  omega

theorem fifteen (h : Level 17 T) (hp : Points 15 T) (hc : Fintype.card ι = 34)
    (hs : ∑ i, deg T i ≤ 156) : False := by
  have hd := degree_six h (by norm_num) (by norm_num) (by decide) Table.inv16 Table.l17
    (n := 34) (e := 72) (by omega) (by omega)
  have ha := high_adjacent h (by norm_num) (by norm_num) (by decide) Table.inv15 Table.l16
    (by omega) (by omega)
  have ht := top_clique h hp.one (by norm_num) hd ha
  have hl := h.low_count (by norm_num) (e := 77) (by omega) fun m c M H h1 h2 =>
    Table.floor_sound (by norm_num) (by norm_num) (by decide) Table.inv17 Table.l18 h1 (by omega)
  have hU := sum_rowsq h ht hl
  have : ((∑ i, deg T i : ℕ):ℝ) ≤ 156 := by exact_mod_cast hs
  refine plain_test h hp hc (by norm_num) ht hd (U := 20) (by push_cast at *; linarith) ?_
  intro S S2 H a1 a2 a3 a4 a5
  push_cast at *
  have b1 : S ≤ 34*(2.75) ∨ 34*2.75 < S := le_or_gt _ _
  rcases b1 with b1 | b1
  · nlinarith [mul_nonneg a1 (sub_nonneg.mpr b1)]
  · nlinarith

/-- The count of the edges at vertices of degree six. -/
theorem high_count (h : Level r T) (hd : ∀ i, deg T i ≤ 6)
    (ha : ∀ v w, v ≠ w → deg T v = 6 → deg T w = 6 → T v w ≠ 0) :
    5*((univ.filter fun i => deg T i = 6).card : ℝ)/8 +
      5/12 * (∑ i, if deg T i = 6 then 0 else ((nb T i).filter fun j => deg T j = 6).card : ℕ) ≤ 7.5 := by
  set A := univ.filter fun i => deg T i = 6 with hA
  have e1 : (∑ i, if deg T i = 6 then 0 else ((nb T i).filter fun j => deg T j = 6).card) =
      ∑ v ∈ A, ((nb T v).filter fun j => deg T j ≠ 6).card := by
    have e (i : ι) : (if deg T i = 6 then 0 else ((nb T i).filter fun j => deg T j = 6).card) =
        ∑ v ∈ A, if (deg T i ≠ 6 ∧ v ∈ nb T i) then 1 else 0 := by
      split
      · rename_i hi; simp [hi]
      · rename_i hi
        rw [← card_filter]
        congr 1; ext j; simp only [mem_filter,hA,mem_univ,true_and]; tauto
    rw [sum_congr rfl fun i _ => e i,sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [← card_filter]
    congr 1; ext j
    have : v ∈ nb T j ↔ j ∈ nb T v := by
      rw [mem_nb,mem_nb,h.symm v j]; exact and_congr_left fun _ => ne_comm
    simp only [mem_filter,mem_univ,true_and,this]; tauto
  have e2 (v : ι) (hv : v ∈ A) : ((nb T v).filter fun j => deg T j ≠ 6).card + A.card = 7 := by
    have h1 := card_filter_add_card_filter_not (s := nb T v) (p := fun j => deg T j = 6)
    have h2 : (nb T v).filter (fun j => deg T j = 6) = A.erase v := by
      ext j
      simp only [mem_filter,mem_erase,hA,mem_univ,true_and,mem_nb]
      constructor
      · rintro ⟨⟨a,_⟩,b⟩; exact ⟨a,b⟩
      · rintro ⟨a,b⟩; exact ⟨⟨a,ha v j a.symm (mem_filter.mp hv).2 b⟩,b⟩
    rw [h2,card_erase_of_mem hv,← deg_eq,(mem_filter.mp hv).2] at h1
    have := card_pos.mpr ⟨v,hv⟩
    simp only [ne_eq]
    omega
  have e3 : ∑ v ∈ A, ((nb T v).filter fun j => deg T j ≠ 6).card = A.card * (7 - A.card) := by
    rw [← smul_eq_mul,← sum_const]
    exact sum_congr rfl fun v hv => by have := e2 v hv; omega
  rw [e1,e3]
  have h7 : A.card ≤ 7 := by
    by_contra! h8
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < A.card by omega)
    have := e2 v hv; omega
  generalize A.card = k at h7
  interval_cases k <;> norm_num

theorem sixteen (h : Level 18 T) (hp : Points 16 T) (hc : Fintype.card ι = 36)
    (hs : ∑ i, deg T i ≤ 166) : False := by
  have hd := degree_six h (by norm_num) (by norm_num) (by decide) Table.inv17 Table.l18
    (n := 35) (e := 77) (by omega) (by omega)
  have ha := high_adjacent h (by norm_num) (by norm_num) (by decide) Table.inv16 Table.l17
    (by omega) (by omega)
  have ht := top_clique h hp.one (by norm_num) hd ha
  have hl (v : ι) : deg T v = 0 ∨ 3 ≤ deg T v := by
    by_contra hv
    obtain ⟨κ,_,S,a1,a2,a3,_⟩ := h.low (by norm_num) (v := v) (by omega) (by omega)
    have := a1.edges_table (by norm_num) (by norm_num) (by decide) Table.inv18 Table.l18' (by omega)
    omega
  have key (i : ι) : rowsq T i ≤ 1 + ((deg T i:ℝ)-3)/8 + (5/8 * (if deg T i = 6 then 1 else 0) +
      5/12 * ((if deg T i = 6 then 0 else ((nb T i).filter fun j => deg T j = 6).card : ℕ):ℝ)) := by
    rcases hl i with h0 | h3
    · have : nb T i = ∅ := card_eq_zero.mp (by rw [← deg_eq]; exact h0)
      rw [rowsq_eq,this,h0]; norm_num
    have h1 := (ht i).row h (by norm_num) (s := deg T i - 3) (by omega)
    rw [Nat.cast_sub h3] at h1
    push_cast at h1
    have hd6 := hd i
    by_cases h6 : deg T i = 6
    · rw [if_pos h6,if_pos h6]; rw [h6] at h1 ⊢; push_cast at *; linarith
    rw [if_neg h6,if_neg h6]
    have h5 : (deg T i:ℝ) ≤ 5 := by exact_mod_cast (show deg T i ≤ 5 by omega)
    by_cases hn : ((nb T i).filter fun j => deg T j = 6) = ∅
    · rw [hn,card_empty]
      have h4 : Top T 4 i := by
        intro S hS hcS
        by_contra! hh
        obtain ⟨A,hA,h2⟩ := h.star_count hp.one i S hS hh
        have hAc := (card_le_card hA).trans hcS
        have s6 : ∑ a ∈ A, deg T a ≤ A.card*5 := by
          rw [← smul_eq_mul,← sum_const]
          refine sum_le_sum fun a ha => ?_
          have h7 : deg T a ≠ 6 := fun h7 => by
            have : a ∈ (nb T i).filter fun j => deg T j = 6 := mem_filter.mpr ⟨hS (hA ha),h7⟩
            rw [hn] at this; exact absurd this (notMem_empty _)
          have := hd a; omega
        omega
      have h8 := h4.row h (by norm_num) (s := deg T i - 4) (by omega)
      have : deg T i = 3 ∨ deg T i = 4 ∨ deg T i = 5 := by omega
      rcases this with h9 | h9 | h9 <;> rw [h9] at h8 ⊢ <;> norm_num at h8 ⊢ <;> linarith
    · have : (1:ℝ) ≤ ((nb T i).filter fun j => deg T j = 6).card := by
        exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
      linarith
  have hU := sum_le_sum fun i (_ : i ∈ univ) => key i
  have hh := high_count h hd ha
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_div,sum_sub_distrib,← mul_sum,← mul_sum,
    sum_boole,sum_const,sum_const,card_univ,hc] at hU
  have : ((∑ i, deg T i : ℕ):ℝ) ≤ 166 := by exact_mod_cast hs
  push_cast at this hh hU
  refine plain_test h hp hc (by norm_num) ht hd (U := 15) (by norm_num at hU ⊢; linarith) ?_
  intro S S2 H a1 a2 a3 a4 a5
  push_cast at *
  have b1 : S ≤ 36*(2.4) ∨ 36*2.4 < S := le_or_gt _ _
  rcases b1 with b1 | b1
  · nlinarith [mul_nonneg a1 (sub_nonneg.mpr b1)]
  · nlinarith

end ContactProofs.PaperA
