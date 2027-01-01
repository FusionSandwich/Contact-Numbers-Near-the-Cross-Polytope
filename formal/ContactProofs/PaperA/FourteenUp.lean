/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FourUpper
import ContactProofs.PaperA.FourFourteen

/-! # The value at `2d+4` points for every dimension from 14 on -/

open Classical Matrix Finset
noncomputable section
namespace ContactProofs.PaperA

variable {ι : Type} [Fintype ι] {T : Matrix ι ι ℝ}

/-- Two vertices of degree six without an edge between them. -/
theorem fourteen_pair (h : Level 16 T) (hp : Points 14 T) (hc : Fintype.card ι = 32)
    (hs : ∑ i, deg T i ≤ 146) (hd : ∀ i, deg T i ≤ 6) {v w : ι} (hne : v ≠ w) (h0 : T v w = 0)
    (hv : deg T v = 6) (hw : deg T w = 6) : False := by
  obtain ⟨a1,a2,a3⟩ := Level.erase_pair (r := 14) h (by norm_num) hne h0
  set S := sub T (univ \ {v,w}) with hS
  obtain ⟨C,c,M,H,b1,b2,b3,b4,b5⟩ := a1.block (by norm_num) (e := 61) (by omega) fun m c M H h1 h2 =>
    Table.floor_sound (by norm_num) (by norm_num) (by decide) Table.inv14 Table.k14 h1 (by omega)
  have hCc : C.card ≤ 30 := (card_le_univ C).trans (by omega)
  have hM6 : M ≤ 6 := by
    obtain ⟨_,_,_,_,_,_,c7,c8⟩ := b1
    rw [← c7,cnt] at c8
    obtain ⟨i,hi⟩ := card_pos.mp c8
    rw [← (mem_filter.mp hi).2]
    exact (deg_sub_le _ _).trans ((deg_sub_le _ _).trans (hd _))
  obtain ⟨rfl,hH⟩ := Table.shape_sound ⟨_,_,_,b1⟩ hCc b2 hM6
  obtain ⟨c1,c2,c3,c4,c5,c6,c7,c8⟩ := b1
  obtain ⟨x,hx⟩ : Points 14 S := hp.sub (univ \ {v,w})
  have hxi : Function.Injective fun i : ↥(univ \ C) => x i.val := by
    intro i j hij
    by_contra hn
    have h1 := hx i.val j.val
    have hn' : i.val ≠ j.val := fun he => hn (Subtype.ext he)
    have h2 : S i.val j.val = 1 := by rw [h1]; simp only at hij; rw [hij]; simp
    have := a1.off _ _ hn'
    linarith
  have hdist (i j : ↥(univ \ {v,w} : Finset ι)) (hj : j ∉ C) (hij : i ≠ j) : dist (x i) (x j) = 1 := by
    have h1 := b4 j hj
    have h2 : S j i = 0 := by
      by_contra h3
      have : i ∈ nb S j := mem_nb.mpr ⟨hij,h3⟩
      rw [deg_eq] at h1
      rw [card_eq_zero.mp h1] at this
      exact absurd this (notMem_empty _)
    rw [a1.symm,hx] at h2
    have h3 : dist (x i) (x j) ^ 2 = 1 := by linarith
    nlinarith [dist_nonneg (x := x i) (y := x j)]
  have hsz : (univ \ C).card + C.card = 30 := by
    rw [card_sdiff_add_card_eq_card (subset_univ C),card_univ]; omega
  refine sphere_absurd c1 (x := fun i => x i.val) (fun i j => hx _ _) c6
    (univ.map ⟨_,hxi⟩) (n := C.card) (k := if C.card = 28 then 10 else if C.card = 27 then 15 else
      if C.card = 26 then 20 else 23) c4 ?_ ?_ ?_ ?_ ?_
  · rw [card_map,card_univ,Fintype.card_coe]; exact hsz
  · change cnt (sub S C) 5 ≤ _
    rw [c7]
    split_ifs <;> omega
  · split_ifs <;> omega
  · intro a ha b hb hab
    obtain ⟨i,_,rfl⟩ := mem_map.mp ha
    obtain ⟨j,_,rfl⟩ := mem_map.mp hb
    exact hdist _ _ (mem_sdiff.mp j.property).2 fun he => hab (congrArg x he)
  · intro i a ha
    obtain ⟨j,_,rfl⟩ := mem_map.mp ha
    exact hdist _ _ (mem_sdiff.mp j.property).2 fun he =>
      (mem_sdiff.mp j.property).2 (by rw [← he]; exact i.property)

theorem fourteen (h : Level 16 T) (hp : Points 14 T) (hc : Fintype.card ι = 32)
    (hs : ∑ i, deg T i ≤ 146) : False := by
  have hd := degree_six h (by norm_num) (by norm_num) (by decide) Table.inv15 Table.k15
    (by omega) (by omega)
  by_cases h6 : ∀ i, deg T i ≤ 5
  · have ht : ∀ i, Top T 3 i := fun i => top_five h hp.one h6 (a := 5) (by norm_num) (by norm_num) i (h6 i)
    have hl := h.low_count (by norm_num) (e := 72) (by omega) fun m c M H h1 h2 =>
      Table.floor_sound (by norm_num) (by norm_num) (by decide) Table.inv16 Table.k16 h1 (by omega)
    have hU := sum_rowsq h ht hl
    have : ((∑ i, deg T i : ℕ):ℝ) ≤ 146 := by exact_mod_cast hs
    refine plain_test h hp hc (by norm_num) ht hd (U := 18.7) (by push_cast at *; linarith) ?_
    intro S S2 H a1 a2 a3 a4 a5
    push_cast at *
    have b1 : S ≤ 32*(2.7) ∨ 32*2.7 < S := le_or_gt _ _
    rcases b1 with b1 | b1
    · nlinarith [mul_nonneg a1 (sub_nonneg.mpr b1)]
    · nlinarith
  push Not at h6
  obtain ⟨v,hv⟩ := h6
  have hv : deg T v = 6 := by have := hd v; omega
  by_cases ha : ∀ w, w ≠ v → deg T w = 6 → T v w ≠ 0
  swap
  · push Not at ha
    obtain ⟨w,h1,h2,h3⟩ := ha
    exact fourteen_pair h hp hc hs hd h1.symm h3 hv h2
  obtain ⟨a1,a2,a3⟩ := Level.erase (r := 15) h (by norm_num) v
  have hp' := hp.sub (univ \ {v})
  have h5 : ∀ i, deg (sub T (univ \ {v})) i ≤ 5 := by
    intro i
    have hi : i.val ≠ v := fun he => (mem_sdiff.mp i.property).2 (mem_singleton.mpr he)
    by_cases h6 : deg T i.val = 6
    · have h7 : v ∈ nb T i.val := mem_nb.mpr ⟨hi.symm,by rw [h.symm]; exact ha _ hi h6⟩
      have h8 : ((nb T i.val).filter fun j => j ∈ univ \ {v}) ⊆ (nb T i.val).erase v := by
        intro j hj
        obtain ⟨hj1,hj2⟩ := mem_filter.mp hj
        exact mem_erase.mpr ⟨fun he => (mem_sdiff.mp hj2).2 (mem_singleton.mpr he),hj1⟩
      rw [deg_sub]
      refine (card_le_card h8).trans ?_
      rw [card_erase_of_mem h7,← deg_eq]; omega
    · have := deg_sub_le (T := T) (univ \ {v}) i
      have := hd i.val; omega
  have ht : ∀ i, Top (sub T (univ \ {v})) 3 i := fun i =>
    top_five a1 hp'.one h5 (a := 5) (by norm_num) (by norm_num) i (h5 i)
  have hl : (univ.filter fun i => deg (sub T (univ \ {v})) i = 1 ∨ deg (sub T (univ \ {v})) i = 2).card ≤ 0 := by
    rw [filter_eq_empty_iff.mpr,card_empty]
    intro i _ hi
    obtain ⟨κ,_,S,c1,c2,c3,_⟩ := a1.low (by norm_num) (v := i) (by omega) (by omega)
    have := c1.edges_table (by norm_num) (by norm_num) (by decide) Table.inv15 Table.k15 (by omega)
    omega
  have hU := sum_rowsq a1 ht hl
  have : ((∑ i, deg (sub T (univ \ {v})) i : ℕ):ℝ) ≤ 134 := by exact_mod_cast (show _ ≤ 134 by omega)
  refine plain_test a1 hp' (m := 31) (by omega) (by norm_num) ht (fun i => (h5 i).trans (by norm_num))
    (U := 13.7) (by push_cast at *; linarith) ?_
  intro S S2 H a1 a2 a3 a4 a5
  push_cast at *
  have b1 : S ≤ 31*(2.4) ∨ 31*2.4 < S := le_or_gt _ _
  rcases b1 with b1 | b1
  · nlinarith [mul_nonneg a1 (sub_nonneg.mpr b1)]
  · nlinarith

variable {d : ℕ} {X : Finset (E d)}

/-- In dimensions 14, 15 and 16 at most `5d+3` noncontacts force the core. -/
theorem four_rank_core (hd : 14 ≤ d) (hd' : d ≤ 16) (hn : X.card = 2*d+4) (hX : Separated X)
    (he : noncontacts X ≤ 5*d+3) : ContainsCross X := by
  by_contra hc
  have h1 := level_of_no_core (by omega) hn hX he hc
  have h2 : Points d (1 - N X) := ⟨fun i => i.val,fun i j => shift_entry X i j⟩
  have h3 := deg_noncontacts hX
  have h4 : Fintype.card X = 2*d+4 := by rw [Fintype.card_coe,hn]
  have : d = 14 ∨ d = 15 ∨ d = 16 := by omega
  rcases this with rfl | rfl | rfl
  · exact fourteen h1 h2 h4 (by omega)
  · exact fifteen h1 h2 h4 (by omega)
  · exact sixteen h1 h2 h4 (by omega)

/-- The value at `2d+4` points for every `d ≥ 14`. -/
theorem four_fourteen (hd : 14 ≤ d) : IsMaxContacts d (2*d+4) (fourValue d) := by
  by_cases h : d ≤ 16
  · exact four_of_containment (by omega) fun _ hn hX he _ => four_rank_core hd h hn hX he
  · exact four_seventeen (by omega)

#print axioms four_fourteen
end ContactProofs.PaperA
