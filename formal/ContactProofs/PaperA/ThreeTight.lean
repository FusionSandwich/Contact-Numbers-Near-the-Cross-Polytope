/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.ThreeEquality
import ContactProofs.PaperA.FourMiddle
import ContactProofs.PaperA.FourLarge

/-! # Proposition `prop:threebudget`

From dimension ten on, at most `5d-8` noncontacts among `2d+3` points force the regular
cross-polytope, and its vertices are the points with fewer than `d` noncontacts. -/

open Classical Matrix Finset
noncomputable section
namespace ContactProofs.PaperA

/-- No reduced matrix at level `r ≥ 28` with `2r+1` vertices has at most `5r-13` edges. -/
theorem Level.no_double_odd {ι : Type} [Fintype ι] {r : ℕ} {T : Matrix ι ι ℝ} (h : Level (r+1) T)
    (hr : 26 ≤ r) (hn : Fintype.card ι = 2*(r+1)+1) (he : (∑ i, deg T i) + 26 ≤ 10*(r+1)) : False := by
  have hdeg (i : ι) : deg T i ≤ 5 := by
    have := h.meets {i} (by rw [card_singleton]; omega)
    rw [sum_singleton,sum_singleton,filter_eq_empty_iff.mpr (fun {j} hj hm =>
      (mem_nb.mp hj).1 (mem_singleton.mp hm)),card_empty,card_singleton] at this
    omega
  have n0 : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨κ,_,S,h',hn',_,hd'⟩ := delete_one h (by omega) (Classical.arbitrary ι) hdeg
  exact h'.after_two hr (by omega) (Or.inl rfl) hd' (by norm_num) (by norm_num)

namespace Table

/-- `a ?| b` is `a || b`. -/
local notation:31 a " ?| " b:30 => @Bool.rec (fun _ => Bool) b true a

/-- No entry with at most `2r+1` vertices and at most `e` edges. -/
def finalOdd (r e : ℕ) (t : Tab) : Bool :=
  all (Cx r-4) fun j => Nat.blt (2*r+1) (t.N 9 (j+5)) ?| Nat.blt e (t.N 9 (j+5)+(j+5))

open Finset in
theorem no_level_odd {r e : ℕ} (hr : 5 ≤ r) (hr' : r ≤ 26) (he : e ≤ 5*r-7) {t : Tab} (h : Inv r t)
    (hf : finalOdd r e t = true) {ι : Type} [Fintype ι] {T : Matrix ι ι ℝ} (hT : Level r T)
    (hn : Fintype.card ι = 2*r+1) (hd : ∑ i, deg T i ≤ 2*e) : False := by
  obtain ⟨C,hcl,h2,h3⟩ := hT.component
  obtain ⟨M,hM3,hM⟩ : ∃ M, 3 ≤ M ∧ ∀ i, deg (sub T C) i ≤ M :=
    ⟨max 3 (Finset.univ.sup (deg (sub T C))),le_max_left _ _,fun i =>
      (Finset.le_sup (f := deg (sub T C)) (Finset.mem_univ i)).trans (le_max_right _ _)⟩
  obtain ⟨m,c,M',H,ht,hm,hx,_,_⟩ := tighten_state hr hM3 _ _ _ _ le_rfl h2 h3 hM
  have hsz := ht.basic.1
  have h5 := ht.five hr
  have hc1 : Fintype.card C ≤ 2*r+1 := by rw [Fintype.card_coe,← hn]; exact Finset.card_le_univ C
  rw [exc_eq] at hx
  have hsum : (∑ i, deg (sub T C) i) + 2*(2*r+1 - Fintype.card C) ≤ 2*e ∨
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

verified o11 : finalOdd 11 42 t11
verified o12 : finalOdd 12 47 t12
verified o13 : finalOdd 13 52 t13
verified o14 : finalOdd 14 57 t14
verified o15 : finalOdd 15 62 t15
verified o16 : finalOdd 16 67 t16
verified o17 : finalOdd 17 72 t17
verified o18 : finalOdd 18 77 t18
verified o19 : finalOdd 19 82 t19
verified o20 : finalOdd 20 87 t20
verified o21 : finalOdd 21 92 t21
verified o22 : finalOdd 22 97 t22
verified o23 : finalOdd 23 102 t23
verified o24 : finalOdd 24 107 t24
verified o25 : finalOdd 25 112 t25
verified o26 : finalOdd 26 117 t26
end Table

variable {d : ℕ} {X : Finset (E d)}

theorem three_interval_tight {d i q k : ℕ} (hd : 10 ≤ d) (hi : 3 ≤ i) (hu : i+1 ≤ d)
    (hq : d+3 ≤ i+q) (he : k ≤ 5*d-8) (hb : (i+1)*q ≤ k) (hs : 2*d+3+i*q ≤ d+1+k+q) : i = 3 := by
  by_contra h
  by_cases h4 : i = 4
  · subst i; omega
  have hi' : 5 ≤ i := by omega
  have hx : 5*d ≤ k+6 := by
    have hl := Nat.mul_le_mul_left (i-1) hq
    have hp := Nat.mul_le_mul_left (i-5) hu
    have h1 := Nat.sub_add_cancel (show 1 ≤ i by omega)
    have h5 := Nat.sub_add_cancel hi'
    generalize i-1 = a at hl h1
    generalize i-5 = b at hp h5
    have h1' := congrArg (fun n => n*(d+3)) h1
    have h1'' := congrArg (fun n => n*(i+q)) h1
    have h5' := congrArg (fun n => n*d) h5
    have h5'' := congrArg (fun n => n*(i+1)) h5
    nlinarith only [hl,hp,hs,h1',h1'',h5',h5'']
  omega

/-- A critical section with fewer than `d` outside points is the full cross-polytope. -/
theorem three_outside_tight (hd : 10 ≤ d) (hn : X.card = 2*d+3) (hX : Separated X)
    (he : noncontacts X ≤ 5*d-8) (hc : ¬ ContainsCross X)
    (c : E d) (hs3 : d+4 ≤ (sphereSlice X c).card) : False := by
  have hs : OnSphere (sphereSlice X c) c := slice_sphere X c
  have hzx : sphereSlice X c ⊆ X := slice_subset _ _
  have hZ := separated_subset hX hzx
  have hmax := hs.size_le hZ
  have hq : (sphereSlice X c).card-d ≤ (criticalParts (N (sphereSlice X c))).card :=
    (hs.critical_bounds hZ).1
  have hb : (X.card-(sphereSlice X c).card+1)*(criticalParts (N (sphereSlice X c))).card ≤
    noncontacts X := sphere_budget_simple hX c
  have ht : X.card+(X.card-(sphereSlice X c).card)*(criticalParts (N (sphereSlice X c))).card ≤
    d+1+noncontacts X+(criticalParts (N (sphereSlice X c))).card := dimension_budget hX c
  have hi := three_interval_tight hd (i := X.card-(sphereSlice X c).card)
    (q := (criticalParts (N (sphereSlice X c))).card)
    (by omega) (by omega) (by omega) he hb (by rw [← hn]; exact ht)
  exact hc ((containsCross_iff _).mpr ⟨_,hzx,hs.full_cross hZ (by omega)⟩)

/-- The reduced distance matrix at `2d+3` points. -/
theorem level_three_tight (hd : 10 ≤ d) (hn : X.card = 2*d+3) (hX : Separated X)
    (he : noncontacts X ≤ 5*d-8) (hc : ¬ ContainsCross X) :
    Level (d+1) (1 - N X) where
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
    exact three_outside_tight hd hn hX he hc c (by change d+4 ≤ Z.card; omega)

theorem three_of_table {e : ℕ} (hd : 10 ≤ d) (hd' : d ≤ 25) (he : e = 5*(d+1)-13) {t : Table.Tab}
    (h : Table.Inv (d+1) t) (hf : Table.finalOdd (d+1) e t = true) (hn : X.card = 2*d+3)
    (hX : Separated X) (hk : noncontacts X ≤ 5*d-8) : ContainsCross X := by
  by_contra hc
  refine Table.no_level_odd (by omega) (by omega) (by omega) h hf
    (level_three_tight hd hn hX hk hc) ?_ ?_
  · rw [Fintype.card_coe]; omega
  · rw [deg_noncontacts hX]; omega

/-- Containment at `2d+3` points with at most `5d-8` noncontacts. -/
theorem three_core_tight (hd : 10 ≤ d) (hn : X.card = 2*d+3) (hX : Separated X)
    (he : noncontacts X ≤ 5*d-8) : ContainsCross X := by
  by_cases hd' : d ≤ 25
  · have : d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 ∨ d = 16 ∨ d = 17 ∨ d = 18 ∨ d = 19 ∨ d = 20 ∨ d = 21 ∨ d = 22 ∨ d = 23 ∨ d = 24 ∨ d = 25:= by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact three_of_table (by omega) (by omega) rfl Table.inv11 Table.o11 hn hX he
    · exact three_of_table (by omega) (by omega) rfl Table.inv12 Table.o12 hn hX he
    · exact three_of_table (by omega) (by omega) rfl Table.inv13 Table.o13 hn hX he
    · exact three_of_table (by omega) (by omega) rfl Table.inv14 Table.o14 hn hX he
    · exact three_of_table (by omega) (by omega) rfl Table.inv15 Table.o15 hn hX he
    · exact three_of_table (by omega) (by omega) rfl Table.inv16 Table.o16 hn hX he
    · exact three_of_table (by omega) (by omega) rfl Table.inv17 Table.o17 hn hX he
    · exact three_of_table (by omega) (by omega) rfl Table.inv18 Table.o18 hn hX he
    · exact three_of_table (by omega) (by omega) rfl Table.inv19 Table.o19 hn hX he
    · exact three_of_table (by omega) (by omega) rfl Table.inv20 Table.o20 hn hX he
    · exact three_of_table (by omega) (by omega) rfl Table.inv21 Table.o21 hn hX he
    · exact three_of_table (by omega) (by omega) rfl Table.inv22 Table.o22 hn hX he
    · exact three_of_table (by omega) (by omega) rfl Table.inv23 Table.o23 hn hX he
    · exact three_of_table (by omega) (by omega) rfl Table.inv24 Table.o24 hn hX he
    · exact three_of_table (by omega) (by omega) rfl Table.inv25 Table.o25 hn hX he
    · exact three_of_table (by omega) (by omega) rfl Table.inv26 Table.o26 hn hX he
  · by_contra hc
    obtain ⟨r,rfl⟩ : ∃ r, d = r := ⟨d,rfl⟩
    refine (level_three_tight hd hn hX he hc).no_double_odd (by omega) ?_ ?_
    · rw [Fintype.card_coe]; omega
    · rw [deg_noncontacts hX]; omega

/-- The vertices of the core are the points with fewer than `d` noncontacts. -/
theorem core_vertices (hd : 5 ≤ d) (hn : X.card = 2*d+3) (hX : Separated X) (f : E d ≃ᵢ E d)
    (hf : (cross d).image f ⊆ X) {x : E d} (hx : x ∈ X) :
    x ∈ (cross d).image f ↔ misses (X.erase x) x < d := by
  have hc : ((cross d).image f).card = 2*d := by
    rw [card_image_of_injective _ f.injective,cross_card]
  constructor
  · intro h
    have h1 := degree_add_misses (X.erase x) x
    have h2 : degree ((cross d).image f) x ≤ degree (X.erase x) x := by
      refine card_le_card fun y hy => ?_
      obtain ⟨hy1,hy2⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨mem_erase.mpr ⟨?_,hf hy1⟩,hy2⟩
      rintro rfl
      simp at hy2
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    obtain ⟨a,-,rfl⟩ := mem_image.mp hz
    rw [degree_isometry,vertex_degree] at h2
    rw [card_erase_of_mem hx] at h1
    omega
  · intro h
    by_contra h0
    have h1 := (cross_degree_bound (by omega) f x fun z hz =>
      hX hx (hf hz) fun h => h0 (h ▸ hz)).1
    have h2 := degree_add_misses ((cross d).image f) x
    have h3 : misses ((cross d).image f) x ≤ misses (X.erase x) x :=
      misses_mono (fun y hy => mem_erase.mpr ⟨fun h => h0 (by rw [← h]; exact hy),hf hy⟩) x
    omega

/-- Proposition `prop:threebudget`. -/
theorem three_budget (hd : 10 ≤ d) (hn : X.card = 2*d+3) (hX : Separated X)
    (he : noncontacts X ≤ 5*d-8) : ∃ Y ⊆ X, Congruent (cross d) Y ∧
      ∀ x ∈ X, x ∈ Y ↔ misses (X.erase x) x < d := by
  obtain ⟨f,hf⟩ := three_core_tight hd hn hX he
  exact ⟨_,hf,⟨f,rfl⟩,fun x hx => core_vertices (by omega) hn hX f hf hx⟩

#print axioms three_budget
end ContactProofs.PaperA
