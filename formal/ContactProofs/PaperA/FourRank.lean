/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.SphereTest
import ContactProofs.PaperA.LevelRows
import ContactProofs.PaperA.States18
import ContactProofs.PaperA.FourMiddle

/-! # The value at `2d+4` points in dimensions 14, 15 and 16

The table leaves a few numbers of edges. They are excluded by the rank test, applied to all points,
to all but one, or to the points which keep an edge after two have been deleted. -/

open Classical Matrix Finset
noncomputable section
namespace ContactProofs.PaperA

variable {ι : Type} [Fintype ι] {r : ℕ} {T : Matrix ι ι ℝ}

/-- The entries are one minus squared distances of points in dimension `d`. -/
def Points (d : ℕ) (T : Matrix ι ι ℝ) : Prop := ∃ x : ι → E d, ∀ i j, T i j = 1 - dist (x i) (x j) ^ 2

theorem Points.sub {d : ℕ} (h : Points d T) (S : Finset ι) : Points d (sub T S) := by
  obtain ⟨x,hx⟩ := h
  exact ⟨fun i => x i.val,fun i j => hx _ _⟩

theorem Points.one {d : ℕ} (h : Points d T) (i : ι) : T i i = 1 := by
  obtain ⟨x,hx⟩ := h; rw [hx]; simp

/-- Control of the `p` largest entries of a row. -/
def Top (T : Matrix ι ι ℝ) (p : ℕ) (i : ι) : Prop := ∀ S ⊆ nb T i, S.card ≤ p → ∑ j ∈ S, T i j ^ 2 ≤ 1

theorem row_nonneg (h : Level r T) (i : ι) : ∀ j ∈ nb T i, 0 ≤ -T i j := fun j hj => by
  have := h.off i j (mem_nb.mp hj).1.symm; linarith

theorem Top.row (h : Level r T) {p : ℕ} (hp : 1 ≤ p) {i : ι} (ht : Top T p i) {s : ℕ}
    (hs : deg T i ≤ p + s) : p * (rowsq T i - 1) ≤ s := by
  rw [rowsq_eq]
  exact (row_bounds' (fun j => T i j ^ 2) (nb T i) (fun _ _ => sq_nonneg _) hp s
    (by rwa [← deg_eq]) fun B hB hc => ht B hB hc).1

theorem Top.square (h : Level r T) {i : ι} (ht : Top T 3 i) (hd : deg T i ≤ 6) :
    11 * rowsq T i ≤ rowR T i ^ 2 + 10 ∧ rowsq T i ≤ rowR T i := by
  have e : rowsq T i = ∑ j ∈ nb T i, (-T i j) ^ 2 := by
    rw [rowsq_eq]; exact sum_congr rfl fun _ _ => by ring
  rw [e,rowR]
  refine ⟨row_square (fun j => -T i j) _ (row_nonneg h i) (by rwa [← deg_eq]) fun B hB hc => ?_,
    sum_le_sum fun j hj => ?_⟩
  · simpa using ht B hB hc
  · have h1 := ht {j} (singleton_subset_iff.mpr hj) (by simp)
    rw [sum_singleton] at h1
    have h2 := row_nonneg h i j hj
    nlinarith

/-- The sum of the squares when the three largest entries are controlled. -/
theorem sum_rowsq (h : Level r T) (ht : ∀ i, Top T 3 i) {L : ℕ}
    (hL : (univ.filter fun i => deg T i = 1 ∨ deg T i = 2).card ≤ L) :
    ∑ i, rowsq T i ≤ (∑ i, deg T i : ℕ)/3 + 2/3*L := by
  have key (i : ι) : rowsq T i ≤ (deg T i:ℝ)/3 + 2/3 * (if deg T i = 1 ∨ deg T i = 2 then 1 else 0) := by
    by_cases h0 : deg T i = 0
    · have : nb T i = ∅ := card_eq_zero.mp (by rw [← deg_eq]; exact h0)
      rw [rowsq_eq,this,h0]; simp
    have h1 := (ht i).row h (by norm_num) (s := deg T i - 3) (by omega)
    push_cast at h1
    split
    · rename_i h2
      rw [show deg T i - 3 = 0 by omega] at h1
      have : (1:ℝ) ≤ deg T i := by exact_mod_cast (show 1 ≤ deg T i by omega)
      push_cast at h1
      linarith
    · rw [Nat.cast_sub (by omega)] at h1
      push_cast at h1
      linarith
  refine (sum_le_sum fun i _ => key i).trans ?_
  rw [sum_add_distrib,← sum_div,← mul_sum,sum_boole]
  push_cast
  have : ((univ.filter fun i => deg T i = 1 ∨ deg T i = 2).card:ℝ) ≤ L := by exact_mod_cast hL
  linarith

/-- The rank test for all points. -/
theorem plain_test {d m : ℕ} (h : Level r T) (hp : Points d T) (hm : Fintype.card ι = m) (hm0 : 0 < m)
    (ht : ∀ i, Top T 3 i) (hd : ∀ i, deg T i ≤ 6) {U : ℝ} (hU : ∑ i, rowsq T i ≤ m + U)
    (hn : ∀ S S2 H : ℝ, 0 ≤ S → H ≤ S → 11*H ≤ S2+10*m → S^2 ≤ m*S2 → H ≤ m+U →
      d*((m:ℝ)^2*(m-1+H)+2*m*S-2*m*S2+S^2) < ((m:ℝ)*(m-1)+S)^2) : False := by
  obtain ⟨x,hx⟩ := hp
  have h1 := rank_test hx hm hm0
  refine absurd h1 (not_le.mpr (hn _ _ _ ?_ ?_ ?_ ?_ hU))
  · exact sum_nonneg fun i _ => sum_nonneg (row_nonneg h i)
  · exact sum_le_sum fun i _ => ((ht i).square h (hd i)).2
  · have := sum_le_sum fun i (_ : i ∈ univ) => ((ht i).square h (hd i)).1
    rw [← mul_sum,sum_add_distrib,sum_const,card_univ,hm,nsmul_eq_mul] at this
    linarith
  · have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset ι)) (f := rowR T)
    rwa [card_univ,hm] at this

/-- Deletion of one vertex, with the matrix. -/
theorem Level.erase (h : Level (r+1) T) (hr : 3 ≤ r) (v : ι) :
    Level r (sub T (univ \ {v})) ∧ Fintype.card ↥(univ \ {v} : Finset ι) + 1 = Fintype.card ι ∧
    (∑ i, deg (sub T (univ \ {v})) i) + 2*deg T v = ∑ i, deg T i := by
  have hc : (univ \ (univ \ {v} : Finset ι)).card = 1 := by
    rw [sdiff_sdiff_right_self,inf_eq_inter,univ_inter,card_singleton]
  refine ⟨?_,?_,?_⟩
  · have := h.delete (univ \ {v}) (by omega)
    rwa [hc,Nat.add_sub_cancel] at this
  · rw [Fintype.card_coe,← card_univ,← card_singleton v]
    exact card_sdiff_add_card_eq_card (subset_univ _)
  · have := deg_compl h.symm {v}
    rw [sum_singleton,sum_singleton,filter_eq_empty_iff.mpr (fun {j} hj hm =>
      (mem_nb.mp hj).1 (mem_singleton.mp hm)),card_empty] at this
    exact this

/-- Deletion of two vertices without an edge between them. -/
theorem Level.erase_pair (h : Level (r+2) T) (hr : 3 ≤ r) {v w : ι} (hne : v ≠ w) (h0 : T v w = 0) :
    Level r (sub T (univ \ {v,w})) ∧ Fintype.card ↥(univ \ {v,w} : Finset ι) + 2 = Fintype.card ι ∧
    (∑ i, deg (sub T (univ \ {v,w})) i) + 2*(deg T v + deg T w) = ∑ i, deg T i := by
  have hp : ({v,w} : Finset ι).card = 2 := card_pair hne
  have hc : (univ \ (univ \ {v,w} : Finset ι)).card = 2 := by
    rw [sdiff_sdiff_right_self,inf_eq_inter,univ_inter,hp]
  refine ⟨?_,?_,?_⟩
  · have := h.delete (univ \ {v,w}) (by omega)
    rwa [hc,Nat.add_sub_cancel] at this
  · rw [Fintype.card_coe,← card_univ,← hp]
    exact card_sdiff_add_card_eq_card (subset_univ _)
  · have := deg_compl h.symm {v,w}
    have e1 : ((nb T v).filter fun j => j ∈ ({v,w} : Finset ι)) = ∅ :=
      filter_eq_empty_iff.mpr fun {j} hj hm => by
        rcases mem_insert.mp hm with rfl | hm
        · exact (mem_nb.mp hj).1 rfl
        · rw [mem_singleton.mp hm] at hj; exact (mem_nb.mp hj).2 h0
    have e2 : ((nb T w).filter fun j => j ∈ ({v,w} : Finset ι)) = ∅ :=
      filter_eq_empty_iff.mpr fun {j} hj hm => by
        rcases mem_insert.mp hm with rfl | hm
        · exact (mem_nb.mp hj).2 (by rw [h.symm]; exact h0)
        · exact (mem_nb.mp hj).1 (mem_singleton.mp hm)
    rw [sum_pair hne,sum_pair hne,e1,e2,card_empty] at this
    exact this

/-- Control of three entries when vertices of degree six are pairwise adjacent. -/
theorem top_clique (h : Level r T) (h1 : ∀ i, T i i = 1) (hr : 17 ≤ r) (hd : ∀ i, deg T i ≤ 6)
    (ha : ∀ v w, v ≠ w → deg T v = 6 → deg T w = 6 → T v w ≠ 0) (i : ι) : Top T 3 i := by
  intro S hS hc
  by_contra! hh
  obtain ⟨A,hA,h2⟩ := h.star_count h1 i S hS hh
  have hAc := (card_le_card hA).trans hc
  have s6 : ∑ a ∈ A, deg T a ≤ 5*A.card + (A.filter fun a => deg T a = 6).card := by
    rw [card_filter,mul_comm,← smul_eq_mul,← sum_const,← sum_add_distrib]
    refine sum_le_sum fun a _ => ?_
    have := hd a
    split <;> omega
  have hf := card_filter_le A fun a => deg T a = 6
  have hi := hd i
  by_cases h6 : 1 < (A.filter fun a => deg T a = 6).card
  · obtain ⟨a,ha1,b,hb1,hab⟩ := one_lt_card.mp h6
    obtain ⟨ha1,ha2⟩ := mem_filter.mp ha1
    obtain ⟨hb1,hb2⟩ := mem_filter.mp hb1
    have h3 := ha a b hab ha2 hb2
    have h4 : 2 ≤ inner T A := by
      have e1 : ({a,b} : Finset ι) ⊆ A := insert_subset ha1 (singleton_subset_iff.mpr hb1)
      have e2 := sum_le_sum_of_subset (f := fun a => ((nb T a).filter fun j => j ∈ A).card) e1
      rw [sum_pair hab] at e2
      have e3 : 0 < ((nb T a).filter fun j => j ∈ A).card :=
        card_pos.mpr ⟨b,mem_filter.mpr ⟨mem_nb.mpr ⟨hab.symm,h3⟩,hb1⟩⟩
      have e4 : 0 < ((nb T b).filter fun j => j ∈ A).card :=
        card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_nb.mpr ⟨hab,by rw [h.symm]; exact h3⟩,ha1⟩⟩
      unfold inner; omega
    omega
  · omega

/-- Control of `p` entries when the center has degree at most `a` and the others at most five. -/
theorem top_five (h : Level r T) (h1 : ∀ i, T i i = 1) (hd : ∀ i, deg T i ≤ 5) {p a : ℕ}
    (hr : a + 3*p < r) (hr' : 1 + 4*p < r) (i : ι) (hi : deg T i ≤ a) : Top T p i := by
  intro S hS hc
  by_contra! hh
  obtain ⟨A,hA,h2⟩ := h.star_count h1 i S hS hh
  have hAc := (card_le_card hA).trans hc
  have s6 : ∑ a ∈ A, deg T a ≤ A.card*5 := by
    rw [← smul_eq_mul,← sum_const]; exact sum_le_sum fun a _ => hd a
  omega

end ContactProofs.PaperA
