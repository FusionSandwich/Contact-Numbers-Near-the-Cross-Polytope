/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.States27
import ContactProofs.PaperA.FourMiddle
import ContactProofs.PaperA.UniqueCore

/-! # Containment at `2d+4` points for the budget reached by the maximizers

From dimension 18 on, `2d+4` points with at most `5d+4` noncontacts contain the regular
cross-polytope. This covers every maximizer. -/

open Classical Matrix Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

namespace Table

open Classical in
/-- The conclusion for a reduced matrix at level `r` with `2r` vertices and at most `5r-6` edges. -/
theorem no_level_equal {r e : ℕ} (hr : 5 ≤ r) (hr' : r ≤ 27) (he : e ≤ 5*r-6) {t : Tab} (h : Inv r t)
    (hf : final r e t = true) {ι : Type} [Fintype ι] {T : Matrix ι ι ℝ} (hT : Level r T)
    (hn : Fintype.card ι = 2*r) (hd : ∑ i, deg T i ≤ 2*e) : False := by
  obtain ⟨C,hcl,h2,h3⟩ := hT.component
  obtain ⟨M,hM3,hM⟩ : ∃ M, 3 ≤ M ∧ ∀ i, deg (sub T C) i ≤ M :=
    ⟨max 3 (Finset.univ.sup (deg (sub T C))),le_max_left _ _,fun i =>
      (Finset.le_sup (f := deg (sub T C)) (Finset.mem_univ i)).trans (le_max_right _ _)⟩
  obtain ⟨m,c,M',H,ht,hm,hx,_,_⟩ := tighten_state hr hM3 _ _ _ _ le_rfl h2 h3 hM
  have hsz := ht.basic.1
  have h5 := ht.five hr
  have hc1 : Fintype.card C ≤ 2*r := by rw [Fintype.card_coe,← hn]; exact Finset.card_le_univ C
  rw [exc_eq] at hx
  have hsum : (∑ i, deg (sub T C) i) + 2*(2*r - Fintype.card C) ≤ 2*e ∨
      (∑ i, deg (sub T C) i) ≤ 2*e := by
    right
    refine le_trans ?_ hd
    refine (Finset.sum_le_sum fun i _ => deg_sub_le C i).trans ?_
    rw [Finset.sum_coe_sort C (fun i => deg T i)]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hs2 : ∑ i, deg (sub T C) i ≤ 2*e := by omega
  have hs3 : ((∑ i, deg (sub T C) i : ℕ) : ℤ) ≤ 2*e := by exact_mod_cast hs2
  have hmc : m + c ≤ e := by
    have : (m:ℤ) ≤ Fintype.card C := by exact_mod_cast hm
    have h6 : (2*(c:ℤ)) ≤ 2*e - 2*Fintype.card C := by linarith
    omega
  have hcx : c ≤ Cx r := by
    have := Nat.le_max_left (4*r-7) (r+28)
    change 4*r-7 ≤ Cx r at this
    omega
  have a1 := (h m c M' H ht (by omega) hcx).1 c le_rfl hcx 9 (min_le_right _ _) le_rfl
  have a2 := (all_iff _ _).mp hf (c-5) (by omega)
  rw [show c-5+5 = c by omega,or_iff,Nat.blt_eq,Nat.blt_eq] at a2
  omega


verified g20 : final 20 94 t20
verified g21 : final 21 99 t21
verified g22 : final 22 104 t22
verified g23 : final 23 109 t23
verified g24 : final 24 114 t24
verified g25 : final 25 119 t25
verified g26 : final 26 124 t26
verified g27 : final 27 129 t27
end Table

variable {d : ℕ} {X : Finset (E d)}

/-- The budgets of a section with between four and `d-1` outside points. -/
theorem four_interval_equal {d i q k : ℕ} (hd : 12 ≤ d) (hi : 4 ≤ i) (hu : i+1 ≤ d)
    (hq : d+4 ≤ i+q) (he : k ≤ 5*d+4) (hb : (i+1)*q ≤ k)
    (hs : 2*d+4+i*q ≤ d+1+k+q) : i = 4 := by
  by_contra h
  by_cases h5 : i = 5
  · subst i; omega
  obtain ⟨a,rfl⟩ : ∃ a, i = 6+a := ⟨i-6,by omega⟩
  obtain ⟨b,rfl⟩ : ∃ b, d = 7+a+b := ⟨d-7-a,by omega⟩
  obtain ⟨c,rfl⟩ : ∃ c, q = 5+b+c := ⟨q-5-b,by omega⟩
  have e1 : (6+a+1)*(5+b+c) = 35 + 5*a + 7*b + a*b + (7+a)*c := by ring
  have e2 : (6+a)*(5+b+c) = 30 + 5*a + 6*b + a*b + (6+a)*c := by ring
  have e3 : (6+a)*c = 6*c + a*c := by ring
  have e4 : b = 0 ∨ b = 1 ∨ b = 2 ∨ 3 ≤ b := by omega
  rcases e4 with rfl | rfl | rfl | h3 <;> omega

/-- A configuration with `2d+4` points and at most `5d+4` noncontacts either contains the core
or has a reduced distance matrix at level `d+2`. -/
theorem level_of_no_core_equal (hd : 12 ≤ d) (hn : X.card = 2*d+4) (hX : Separated X)
    (he : noncontacts X ≤ 5*d+4) (hc : ¬ ContainsCross X) : Level (d+2) (1 - N X) where
  symm i j := by rw [shift_entry,shift_entry,dist_comm]
  off i j hij := by
    have := N_nonneg X hX i j
    rw [Matrix.sub_apply,Matrix.one_apply_ne hij]
    linarith
  one := ⟨fun _ => 1,fun _ => one_pos,fun u hu => centered X u (by simpa [dotProduct] using hu)⟩
  neg := by
    by_contra! h
    have hp : (1 - N X).PosSemidef := psd_of_energy (N_hermitian X) fun u =>
      (h (fun i => |u i|) fun _ => abs_nonneg _).trans (energy_abs_le (N_nonneg X hX) u)
    obtain ⟨c,hs⟩ := common_sphere X hX (by omega) hp
    have := hs.size_le hX
    omega
  null := by
    have := nullity X
    refine le_trans ?_ this
    omega
  sphere := by
    intro y hy h0 hk
    obtain ⟨c,hz⟩ := sphere_of_support hy h0 hk
    let Z := sphereSlice X c
    have hcard : (univ.filter fun i => ((1 - N X) *ᵥ y) i ≠ 0).card + Z.card = X.card := by
      have e1 := card_filter_add_card_filter_not (s := (univ : Finset X))
        (p := fun i => ((1 - N X) *ᵥ y) i ≠ 0)
      rw [card_univ,Fintype.card_coe] at e1
      rw [← e1]
      congr 1
      have hzx : Z ⊆ X := slice_subset X c
      refine (card_bij (fun i _ => i.val) (fun i hi => ?_) (fun _ _ _ _ h => Subtype.ext h)
        fun z hzz => ⟨⟨z,hzx hzz⟩,?_,rfl⟩).symm
      · exact (hz i).mp (not_not.mp (mem_filter.mp hi).2)
      · exact mem_filter.mpr ⟨mem_univ _,not_not.mpr ((hz ⟨z,hzx hzz⟩).mpr hzz)⟩
    by_contra! hlt
    let q := (criticalParts (N Z)).card
    have hs : OnSphere Z c := slice_sphere X c
    have hzx : Z ⊆ X := slice_subset _ _
    have hZ := separated_subset hX hzx
    have hmax := hs.size_le hZ
    have hq : Z.card-d ≤ q := (hs.critical_bounds hZ).1
    have hb : (X.card-Z.card+1)*q ≤ noncontacts X := sphere_budget_simple hX c
    have ht : X.card+(X.card-Z.card)*q ≤ d+1+noncontacts X+q := dimension_budget hX c
    have hi := four_interval_equal hd (i := X.card-Z.card) (q := q)
      (by omega) (by omega) (by omega) he hb (by rw [← hn]; exact ht)
    exact hc ((containsCross_iff _).mpr ⟨Z,hzx,hs.full_cross hZ (by omega)⟩)


theorem core_of_table_equal {t : Table.Tab} (hd : 18 ≤ d) (hd' : d ≤ 25)
    (h : Table.Inv (d+2) t) (hf : Table.final (d+2) (5*d+4) t = true) (hn : X.card = 2*d+4)
    (hX : Separated X) (hk : noncontacts X ≤ 5*d+4) : ContainsCross X := by
  by_contra hc
  refine Table.no_level_equal (by omega) (by omega) (by omega) h hf
    (level_of_no_core_equal (by omega) hn hX hk hc) ?_ ?_
  · rw [Fintype.card_coe]; omega
  · rw [deg_noncontacts hX]; omega

/-- From dimension 18 on, at most `5d+4` noncontacts force the core. -/
theorem four_core_equal (hd : 18 ≤ d) (hn : X.card = 2*d+4) (hX : Separated X)
    (he : noncontacts X ≤ 5*d+4) : ContainsCross X := by
  by_cases h26 : 26 ≤ d
  · by_contra hc
    refine (level_of_no_core_equal (by omega) hn hX he hc).no_double h26 ?_ ?_
    · rw [Fintype.card_coe]; omega
    · rw [deg_noncontacts hX]; omega
  have : d = 18 ∨ d = 19 ∨ d = 20 ∨ d = 21 ∨ d = 22 ∨ d = 23 ∨ d = 24 ∨ d = 25 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact core_of_table_equal (by norm_num) (by norm_num) Table.inv20 Table.g20 hn hX he
  · exact core_of_table_equal (by norm_num) (by norm_num) Table.inv21 Table.g21 hn hX he
  · exact core_of_table_equal (by norm_num) (by norm_num) Table.inv22 Table.g22 hn hX he
  · exact core_of_table_equal (by norm_num) (by norm_num) Table.inv23 Table.g23 hn hX he
  · exact core_of_table_equal (by norm_num) (by norm_num) Table.inv24 Table.g24 hn hX he
  · exact core_of_table_equal (by norm_num) (by norm_num) Table.inv25 Table.g25 hn hX he
  · exact core_of_table_equal (by norm_num) (by norm_num) Table.inv26 Table.g26 hn hX he
  · exact core_of_table_equal (by norm_num) (by norm_num) Table.inv27 Table.g27 hn hX he

/-- Every maximizer at `2d+4` points contains exactly one core from dimension 18 on. -/
theorem four_maximizer_core (hd : 18 ≤ d) (hn : X.card = 2*d+4) (hX : Separated X)
    (hc : fourValue d ≤ contacts X) :
    ∃! S : Finset (E d), S ⊆ X ∧ Congruent (cross d) S := by
  have hcard := many_choose (show 1 ≤ d by omega) 4
  have he : noncontacts X ≤ 5*d+4 := by
    obtain ⟨a,rfl⟩ : ∃ a, d = a+1 := ⟨d-1,by omega⟩
    rw [noncontacts,hn,hcard]
    unfold fourValue at hc
    rw [show Nat.choose 4 2 = 6 by decide]
    simp only [Nat.add_sub_cancel] at *
    have h1 : 2*(a+1)^2+2*(a+1)+2 ≤ contacts X := le_trans (by split <;> omega) hc
    have h2 : 2*(a+1)*a = 2*(a+1)^2 - 2*(a+1) := by
      have : 2*(a+1)*a + 2*(a+1) = 2*(a+1)^2 := by ring
      omega
    have h3 : 2*(a+1) ≤ 2*(a+1)^2 := by nlinarith
    omega
  obtain ⟨S,hS,f,rfl⟩ := (containsCross_iff X).mp (four_core_equal hd hn hX he)
  refine ⟨_,⟨hS,f,rfl⟩,?_⟩
  rintro S' ⟨hS',g,rfl⟩
  exact core_unique (j := 4) (by omega) hX hn g f hS' hS

#print axioms four_core_equal
#print axioms four_maximizer_core
end ContactProofs.PaperA
