/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.StateCheck
import ContactProofs.PaperA.RowShape

/-! # Stars, small degrees and the table

A failure of the bound for a few entries in a row gives a star with many neighbors. Vertices of
degree one or two are eliminated at the cost of an edge. -/

open Classical Matrix Finset
noncomputable section
namespace ContactProofs.PaperA

variable {ι : Type} [Fintype ι] {r : ℕ} {T : Matrix ι ι ℝ}

/-- The number of neighbors of `a` in `A`, summed over `A`. -/
def inner (T : Matrix ι ι ℝ) (A : Finset ι) : ℕ := ∑ a ∈ A, ((nb T a).filter fun j => j ∈ A).card

theorem Level.star_count (h : Level r T) (h1 : ∀ i, T i i = 1) (i : ι) (S : Finset ι)
    (hS : S ⊆ nb T i) (hc : 1 < ∑ j ∈ S, T i j ^ 2) :
    ∃ A ⊆ S, r + 2*A.card + PaperA.inner T A ≤ deg T i + ∑ a ∈ A, deg T a ∨
      (A.Nonempty ∧ r + A.card + PaperA.inner T A ≤ 1 + ∑ a ∈ A, deg T a) := by
  obtain ⟨K,hK,⟨k,hk⟩,hb⟩ := h.star h1 i S hS hc
  let A := K.erase i
  have hAS : A ⊆ S := fun j hj => by
    obtain ⟨h1,h2⟩ := mem_erase.mp hj
    exact (mem_insert.mp (hK h2)).resolve_left h1
  have hi (j : ι) (hj : j ∈ A) : i ∈ nb T j := by
    have := mem_nb.mp (hS (hAS hj))
    exact mem_nb.mpr ⟨this.1.symm,by rw [h.symm]; exact this.2⟩
  let F : ι → Finset ι := fun j => ((nb T j).filter fun l => l ∉ A).erase i
  have hF (j : ι) (hj : j ∈ A) : (F j).card + ((nb T j).filter fun l => l ∈ A).card + 1 = deg T j := by
    have hiA : i ∉ A := fun hh => (mem_erase.mp hh).1 rfl
    have e1 : (F j).card + 1 = ((nb T j).filter fun l => l ∉ A).card :=
      card_erase_add_one (mem_filter.mpr ⟨hi j hj,hiA⟩)
    have e2 := card_filter_add_card_filter_not (s := nb T j) (p := fun l => l ∈ A)
    rw [deg_eq]; omega
  have hU : (A.biUnion F).card + PaperA.inner T A + A.card ≤ ∑ a ∈ A, deg T a := by
    have e1 : (A.biUnion F).card ≤ ∑ j ∈ A, (F j).card := card_biUnion_le
    have e2 : ∑ j ∈ A, ((F j).card + ((nb T j).filter fun l => l ∈ A).card + 1) = ∑ a ∈ A, deg T a :=
      sum_congr rfl hF
    rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_one] at e2
    unfold PaperA.inner
    omega
  refine ⟨A,hAS,?_⟩
  by_cases hiK : i ∈ K
  · left
    have hKA : K = insert i A := (insert_erase hiK).symm
    have hsub : bd T K ⊆ (nb T i \ A) ∪ A.biUnion F := by
      intro l hl
      obtain ⟨hlK,j,hj,hT⟩ := mem_bd.mp hl
      rw [hKA,mem_insert,not_or] at hlK
      rcases mem_insert.mp (hKA ▸ hj) with rfl | hj
      · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_nb.mpr ⟨hlK.1,hT⟩,hlK.2⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨j,hj,mem_erase.mpr ⟨hlK.1,mem_filter.mpr
          ⟨mem_nb.mpr ⟨fun he => hlK.2 (he ▸ hj),hT⟩,hlK.2⟩⟩⟩)
    have hc1 := (card_le_card hsub).trans (card_union_le _ _)
    have hc2 : (nb T i \ A).card + A.card = deg T i := by
      rw [deg_eq]; exact card_sdiff_add_card_eq_card (hAS.trans hS)
    omega
  · right
    have hKA : K = A := (erase_eq_of_notMem hiK).symm
    have hsub : bd T K ⊆ insert i (A.biUnion F) := by
      intro l hl
      obtain ⟨hlK,j,hj,hT⟩ := mem_bd.mp hl
      rw [hKA] at hlK hj
      by_cases hli : l = i
      · exact mem_insert.mpr (Or.inl hli)
      · exact mem_insert_of_mem (mem_biUnion.mpr ⟨j,hj,mem_erase.mpr ⟨hli,mem_filter.mpr
          ⟨mem_nb.mpr ⟨fun he => hlK (he ▸ hj),hT⟩,hlK⟩⟩⟩)
    have hc1 := (card_le_card hsub).trans (card_insert_le _ _)
    exact ⟨⟨k,hKA ▸ hk⟩,by omega⟩

/-- Elimination of a vertex of degree one or two. -/
theorem Level.low (h : Level r T) (hr : 5 ≤ r) {v : ι} (h1 : 1 ≤ deg T v) (h2 : deg T v ≤ 2) :
    ∃ (κ : Type) (_ : Fintype κ) (S : Matrix κ κ ℝ), Level r S ∧
      Fintype.card κ + 1 = Fintype.card ι ∧ (∑ i, deg S i) + 2 ≤ ∑ i, deg T i ∧
      ∀ i, i ≠ v → i ∉ nb T v → ∃ j, deg S j = deg T i := by
  have hp : 0 < T v v := by
    by_contra! hn
    have := h.diag hn
    omega
  have hcard : Fintype.card ↥(univ.erase v) + 1 = Fintype.card ι := by
    rw [Fintype.card_coe,card_erase_of_mem (mem_univ _),card_univ]
    have := h.size
    omega
  refine ⟨_,inferInstance,_,h.pivot hp,hcard,?_,fun i hi hm =>
    ⟨⟨i,mem_erase.mpr ⟨hi,mem_univ _⟩⟩,deg_pivot_eq h.symm _ hm⟩⟩
  have := exc_pivot h.symm h1 h2
  rw [exc_eq,exc_eq] at this
  omega

/-- A reduced matrix gives a state with at most as many vertices and edges. -/
theorem Level.state (h : Level r T) (hr : 5 ≤ r) : ∃ m c M H, State r m c M H ∧
    m ≤ Fintype.card ι ∧ 2*(m+c) ≤ ∑ i, deg T i := by
  obtain ⟨C,hcl,h2,h3⟩ := h.component
  obtain ⟨M,hM3,hM⟩ : ∃ M, 3 ≤ M ∧ ∀ i, deg (sub T C) i ≤ M :=
    ⟨max 3 (Finset.univ.sup (deg (sub T C))),le_max_left _ _,fun i =>
      (Finset.le_sup (f := deg (sub T C)) (Finset.mem_univ i)).trans (le_max_right _ _)⟩
  obtain ⟨m,c,M',H,ht,hm,hx,_,_⟩ := tighten_state hr hM3 _ _ _ _ le_rfl h2 h3 hM
  have hc1 : Fintype.card C ≤ Fintype.card ι := by
    rw [Fintype.card_coe]; exact card_le_univ C
  rw [exc_eq] at hx
  have hs : (∑ i, deg (sub T C) i) ≤ ∑ i, deg T i := by
    refine (Finset.sum_le_sum fun i _ => deg_sub_le C i).trans ?_
    rw [Finset.sum_coe_sort C (fun i => deg T i)]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  exact ⟨m,c,M',H,ht,hm.trans hc1,by omega⟩

/-- When no state has fewer edges, all edges belong to one block with degrees at least three. -/
theorem Level.block (h : Level r T) (hr : 5 ≤ r) {e : ℕ} (he : ∑ i, deg T i ≤ 2*e)
    (hmin : ∀ m c M H, State r m c M H → m ≤ Fintype.card ι → e ≤ m+c) :
    ∃ (C : Finset ι) (c M H : ℕ), IsState (sub T C) r C.card c M H ∧ C.card + c = e ∧
      (∀ i ∈ C, deg T i ≤ M ∧ 3 ≤ deg T i) ∧ (∀ i, i ∉ C → deg T i = 0) ∧
      (univ.filter fun i => deg T i = M).card = H := by
  obtain ⟨C,hcl,h2,h3⟩ := h.component
  have hs : (∑ i : C, deg (sub T C) i) + ∑ i ∈ univ \ C, deg T i = ∑ i, deg T i := by
    rw [← sum_sdiff (subset_univ C),add_comm]
    congr 1
    rw [← sum_coe_sort C (fun i => deg T i)]
    exact sum_congr rfl fun i _ => deg_closed hcl i
  have hc1 : Fintype.card C ≤ Fintype.card ι := by
    rw [Fintype.card_coe]; exact card_le_univ C
  have hd : ∀ i : C, 3 ≤ deg (sub T C) i := by
    by_contra! hc
    obtain ⟨v,hv⟩ := hc
    have hz := h2.size
    obtain ⟨κ,_,S,a1,a2,a3,_⟩ := h2.low hr (h3.deg_pos (by omega) v) (by omega)
    obtain ⟨m,c,M,H,b1,b2,b3⟩ := a1.state hr
    have := hmin m c M H b1 (by omega)
    omega
  have : Nonempty C := Fintype.card_pos_iff.mp (by have := h2.size; omega)
  obtain ⟨x,hx⟩ := Finite.exists_max (deg (sub T C))
  obtain ⟨c,hc⟩ := exc_two h2.symm (sum_nonneg fun i _ => by have := hd i; omega)
  have hst : IsState (sub T C) r C.card c (deg (sub T C) x) (cnt (sub T C) (deg (sub T C) x)) :=
    ⟨h2,h3,hd,Fintype.card_coe C,hc,hx,rfl,card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩⟩
  have hm := hmin _ _ _ _ ⟨_,_,_,hst⟩ (by rwa [Fintype.card_coe] at hc1)
  rw [exc_eq,Fintype.card_coe] at hc
  have h0 : ∑ i ∈ univ \ C, deg T i = 0 := by omega
  have h0' (i : ι) (hi : i ∉ C) : deg T i = 0 :=
    sum_eq_zero_iff.mp h0 i (mem_sdiff.mpr ⟨mem_univ _,hi⟩)
  refine ⟨C,c,_,_,hst,by omega,fun i hi => ?_,h0',?_⟩
  · rw [← deg_closed hcl ⟨i,hi⟩]; exact ⟨hx _,hd _⟩
  · unfold cnt
    rw [← card_map (Function.Embedding.subtype _)]
    congr 1
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_map,Function.Embedding.subtype_apply]
    constructor
    · intro hi
      have hiC : i ∈ C := by
        by_contra hn
        have := hd x; have := h0' i hn; omega
      exact ⟨⟨i,hiC⟩,by rw [deg_closed hcl]; exact hi,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      rw [← hj,deg_closed hcl]

/-- Vertices of degree one or two when one elimination leaves no edge to spare. -/
theorem Level.low_count (h : Level r T) (hr : 5 ≤ r) {e : ℕ} (he : ∑ i, deg T i ≤ 2*e+2)
    (hmin : ∀ m c M H, State r m c M H → m + 1 ≤ Fintype.card ι → e ≤ m+c) :
    (univ.filter fun i => deg T i = 1 ∨ deg T i = 2).card ≤ 3 := by
  by_cases hv : ∃ v, deg T v = 1 ∨ deg T v = 2
  swap
  · push Not at hv
    rw [filter_eq_empty_iff.mpr fun {i} _ => by have := hv i; tauto]
    simp
  obtain ⟨v,hv⟩ := hv
  obtain ⟨κ,_,S,a1,a2,a3,a4⟩ := h.low hr (v := v) (by omega) (by omega)
  have hsub : (univ.filter fun i => deg T i = 1 ∨ deg T i = 2) ⊆ insert v (nb T v) := by
    intro i hi
    have hi := (mem_filter.mp hi).2
    by_contra hn
    rw [mem_insert,not_or] at hn
    obtain ⟨j,hj⟩ := a4 i hn.1 hn.2
    obtain ⟨μ,_,R,b1,b2,b3,_⟩ := a1.low hr (v := j) (by omega) (by omega)
    obtain ⟨m,c,M,H,c1,c2,c3⟩ := b1.state hr
    have := hmin m c M H c1 (by omega)
    omega
  refine (card_le_card hsub).trans ((card_insert_le _ _).trans ?_)
  rw [← deg_eq]; omega

namespace Table

/-- At least `e` edges for at most `n` vertices. -/
def floor (r n e : ℕ) (t : Tab) : Bool :=
  all (Cx r-4) fun j => Nat.blt n (t.N 9 (j+5)) || Nat.ble e (t.N 9 (j+5)+(j+5))

theorem floor_sound {r n e : ℕ} (hr : 5 ≤ r) (hn : n ≤ r+27) (he : e ≤ Cx r + r + 1) {t : Tab} (h : Inv r t)
    (hf : floor r n e t = true) {m c M H : ℕ} (hs : State r m c M H) (hm : m ≤ n) : e ≤ m+c := by
  have h5 := hs.five hr
  have h6 := hs.basic.1
  by_contra! hc
  have hcx : c ≤ Cx r := by omega
  have a1 := (h m c M H hs (by omega) hcx).1 c le_rfl hcx 9 (min_le_right _ _) le_rfl
  have a2 := (all_iff _ _).mp hf (c-5) (by omega)
  rw [show c-5+5 = c by omega,Bool.or_eq_true,Nat.blt_eq,Nat.ble_eq] at a2
  omega

end Table
end ContactProofs.PaperA
