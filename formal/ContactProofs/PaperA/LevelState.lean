/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.LevelTop

/-! # States of reduced matrices

A state records the level, the number of vertices, half the excess, the maximum degree and the
number of vertices of maximum degree. Deleting a vertex of maximum degree leads to a state at
the previous level, with a bound for the number of vertices of maximum degree. -/

open Classical Matrix Finset
noncomputable section
namespace ContactProofs.PaperA

variable {ι : Type*} [Fintype ι] {r : ℕ} {T : Matrix ι ι ℝ}

/-- The number of vertices of degree `M`. -/
def cnt (T : Matrix ι ι ℝ) (M : ℕ) : ℕ := (univ.filter fun i => deg T i = M).card

def IsState (T : Matrix ι ι ℝ) (r n c M H : ℕ) : Prop :=
  Level r T ∧ Conn T ∧ (∀ i, 3 ≤ deg T i) ∧ Fintype.card ι = n ∧ exc T = 2*c ∧
    (∀ i, deg T i ≤ M) ∧ cnt T M = H ∧ 0 < H

def State (r n c M H : ℕ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (T : Matrix κ κ ℝ), IsState T r n c M H

/-- Comparison of the numbers of vertices of degree `M` in a matrix on a subset. -/
theorem cnt_le {M : ℕ} (S B : Finset ι) (T' : Matrix S S ℝ)
    (h : ∀ i, i ∉ B → deg T i = M → ∃ hi : i ∈ S, deg T' ⟨i,hi⟩ = M) :
    cnt T M ≤ cnt T' M + B.card := by
  have hs : (univ.filter fun i => deg T i = M) ⊆
      ((univ.filter fun i => deg T' i = M).map (Function.Embedding.subtype _)) ∪ B := by
    intro i hi
    by_cases hB : i ∈ B
    · exact mem_union_right _ hB
    · obtain ⟨h1,h2⟩ := h i hB (mem_filter.mp hi).2
      exact mem_union_left _ (mem_map.mpr ⟨⟨i,h1⟩,mem_filter.mpr ⟨mem_univ _,h2⟩,rfl⟩)
  refine (card_le_card hs).trans ((card_union_le _ _).trans ?_)
  rw [card_map]; rfl

/-- Degrees after eliminating a vertex of degree at most two do not grow. -/
theorem deg_pivot_le (hs : ∀ i j, T i j = T j i) {v : ι} (h2 : deg T v ≤ 2)
    (i : ↥(univ.erase v)) : deg (pivot T v) i ≤ deg T i.val := by
  have hi : i.val ≠ v := (mem_erase.mp i.property).1
  have hsub : (nb (pivot T v) i).map (Function.Embedding.subtype _) ⊆
      (nb T i.val).erase v ∪ (if i.val ∈ nb T v then (nb T v).erase i.val else ∅) := by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := mem_map.mp hj
    obtain ⟨h1,h2⟩ := mem_nb.mp hk
    have hki : k.val ≠ i.val := fun he => h1 (Subtype.ext he)
    have hkv : k.val ≠ v := (mem_erase.mp k.property).1
    simp only [Function.Embedding.subtype_apply]
    by_cases hT : T i.val k.val = 0
    · have h3 : T i.val v * T v k.val / T v v ≠ 0 := by
        intro h3; apply h2; simp only [pivot,hT,h3,sub_zero]
      have h4 : T i.val v * T v k.val ≠ 0 := fun h => h3 (by rw [h,zero_div])
      have h5 : i.val ∈ nb T v := mem_nb.mpr ⟨hi,by rw [hs]; exact left_ne_zero_of_mul h4⟩
      rw [if_pos h5]
      exact mem_union_right _ (mem_erase.mpr ⟨hki,mem_nb.mpr ⟨hkv,right_ne_zero_of_mul h4⟩⟩)
    · exact mem_union_left _ (mem_erase.mpr ⟨hkv,mem_nb.mpr ⟨hki,hT⟩⟩)
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_map,← deg_eq] at hc
  by_cases hm : i.val ∈ nb T v
  · have hv : v ∈ nb T i.val := mem_nb.mpr ⟨hi.symm,by rw [hs]; exact (mem_nb.mp hm).2⟩
    have hp := card_pos.mpr ⟨v,hv⟩
    rw [if_pos hm,card_erase_of_mem hv,card_erase_of_mem hm,← deg_eq,← deg_eq] at hc
    rw [← deg_eq] at hp
    omega
  · rw [if_neg hm,card_empty] at hc
    have := card_erase_le (s := nb T i.val) (a := v)
    rw [← deg_eq] at this
    omega

theorem deg_pivot_eq (hs : ∀ i j, T i j = T j i) {v : ι} (i : ↥(univ.erase v))
    (hm : i.val ∉ nb T v) : deg (pivot T v) i = deg T i.val := by
  have hi : i.val ≠ v := (mem_erase.mp i.property).1
  have h0 : T i.val v = 0 := by
    by_contra h; exact hm (mem_nb.mpr ⟨hi,by rw [hs]; exact h⟩)
  rw [deg_eq,deg_eq,← card_map (Function.Embedding.subtype _)]
  congr 1
  ext j
  simp only [mem_map,mem_nb,Function.Embedding.subtype_apply,pivot,h0,zero_mul,zero_div,sub_zero]
  constructor
  · rintro ⟨k,⟨h1,h2⟩,rfl⟩
    exact ⟨fun he => h1 (Subtype.ext he),h2⟩
  · rintro ⟨h1,h2⟩
    exact ⟨⟨j,mem_erase.mpr ⟨fun he => h2 (by rw [he]; exact h0),mem_univ _⟩⟩,
      ⟨fun he => h1 (congrArg Subtype.val he),h2⟩,rfl⟩

theorem exc_two (hs : ∀ i j, T i j = T j i) (h : 0 ≤ exc T) : ∃ c : ℕ, exc T = 2*c := by
  have h1 : Even (exc T) := by
    rw [exc_eq]
    exact Even.sub (by exact_mod_cast deg_even hs) (even_two_mul _)
  obtain ⟨c,hc⟩ := h1
  exact ⟨c.toNat,by omega⟩

theorem tighten_state (hr : 5 ≤ r) {M : ℕ} (hM : 3 ≤ M) (n : ℕ) : ∀ (κ : Type) (_ : Fintype κ)
    (T : Matrix κ κ ℝ), Fintype.card κ ≤ n → Level r T → Conn T → (∀ i, deg T i ≤ M) →
    ∃ m c M' H', State r m c M' H' ∧ m ≤ Fintype.card κ ∧ 2*(c:ℤ) ≤ exc T ∧ M' ≤ M ∧
      cnt T M + 2*m ≤ 2*Fintype.card κ + (if M' = M then H' else 0) := by
  induction n with
  | zero =>
    intro κ _ T hn h _ _
    have := h.size
    omega
  | succ n ih =>
    intro κ _ T hn h hc hle
    by_cases hd : ∀ i, 3 ≤ deg T i
    · have : Nonempty κ := Fintype.card_pos_iff.mp (by have := h.size; omega)
      obtain ⟨x,hx⟩ := Finite.exists_max (deg T)
      obtain ⟨c,he⟩ := exc_two h.symm (sum_nonneg fun i _ => by have := hd i; omega)
      refine ⟨_,c,deg T x,_,⟨κ,_,T,h,hc,hd,rfl,he,hx,rfl,
        card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩⟩,le_rfl,he.symm.le,hle x,?_⟩
      split
      · rename_i h1; rw [h1]; omega
      · rename_i h1
        have : cnt T M = 0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr fun {i} _ hi => h1
          (le_antisymm (hle x) (hi ▸ hx i)))
        omega
    push Not at hd
    obtain ⟨v,hv⟩ := hd
    have hp : 0 < T v v := by
      by_contra! hn
      have := h.diag hn
      omega
    have h1 := hc.deg_pos (by have := h.size; omega) v
    have hcard : Fintype.card ↥(univ.erase v) + 1 = Fintype.card κ := by
      rw [Fintype.card_coe,card_erase_of_mem (mem_univ _),card_univ]
      have := h.size
      omega
    obtain ⟨m,c,M',H',ht,hm,hx,hM',hH⟩ := ih _ _ (pivot T v) (by omega) (h.pivot hp)
      (hc.pivot h.symm h.off hp) (fun i => (deg_pivot_le h.symm (by omega) i).trans (hle _))
    have h2 : cnt T M ≤ cnt (pivot T v) M + (nb T v).card := by
      refine cnt_le (univ.erase v) (nb T v) (pivot T v) fun i hi hiM => ?_
      have hiv : i ≠ v := by rintro rfl; omega
      exact ⟨mem_erase.mpr ⟨hiv,mem_univ _⟩,by
        rw [deg_pivot_eq h.symm ⟨i,mem_erase.mpr ⟨hiv,mem_univ _⟩⟩ hi,hiM]⟩
    rw [← deg_eq] at h2
    exact ⟨m,c,M',H',ht,by omega,hx.trans (exc_pivot h.symm h1 (by omega)),hM',by omega⟩

/-- Numerical relations in a state. -/
theorem State.basic {n c M H : ℕ} (h : State r n c M H) : r+1 ≤ n ∧ M+1 ≤ n ∧ 3 ≤ M ∧ H ≤ n ∧
    0 < H ∧ n + (M-3)*H ≤ 2*c ∧ 2*c + (n-H) ≤ (M-2)*n ∧ (M = 3 → H = n) := by
  obtain ⟨κ,_,T,h,_,hd,rfl,hx,hM,hH,hH0⟩ := h
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (univ.filter fun i => deg T i = M).card by rw [← hH] at hH0; exact hH0)
  have hv := (mem_filter.mp hv).2
  have hM3 : 3 ≤ M := hv ▸ hd v
  have hHn : H ≤ Fintype.card κ := by rw [← hH]; exact card_le_univ _
  have hsum : ∑ i, (deg T i - 2) = 2*c := by
    have : ((∑ i, (deg T i - 2) : ℕ) : ℤ) = exc T := by
      push_cast
      exact sum_congr rfl fun i _ => by have := hd i; omega
    rw [hx] at this
    exact_mod_cast this
  have hcnt : ∑ i, (if deg T i = M then 1 else 0) = H := by rw [← hH,cnt,card_filter]
  have hcnt' : ∑ i, (if deg T i = M then 0 else 1) = Fintype.card κ - H := by
    have : ∑ i, (if deg T i = M then 1 else 0) + ∑ i, (if deg T i = M then 0 else 1) = Fintype.card κ := by
      rw [← sum_add_distrib,sum_congr rfl fun i _ => (show _ = 1 by split <;> rfl)]
      simp
    omega
  refine ⟨h.size,hv ▸ deg_le h.symm v,hM3,hHn,hH0,?_,?_,?_⟩
  · rw [← hsum,← hcnt,mul_sum,← card_univ,card_eq_sum_ones,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have := hd i
    split <;> omega
  · rw [← hsum,← hcnt',← sum_add_distrib]
    have : (M-2)*Fintype.card κ = ∑ _i : κ, (M-2) := by
      rw [sum_const,card_univ,smul_eq_mul,mul_comm]
    rw [this]
    refine sum_le_sum fun i _ => ?_
    have := hd i
    have := hM i
    split <;> omega
  · rintro rfl
    rw [← hH,cnt,filter_true_of_mem fun i _ => le_antisymm (hM i) (hd i),card_univ]

theorem deg_closed {C : Finset ι} (hc : Closed T C) (i : C) : deg (sub T C) i = deg T i.val := by
  rw [deg_sub,filter_true_of_mem,deg_eq]
  intro j hj
  by_contra hn
  exact (mem_nb.mp hj).2 (hc i.val i.property j hn)

/-- One step of the recursion. -/
theorem State.step {n c M H : ℕ} (h : State r n c M H) (hr : 6 ≤ r) :
    ∃ m c' M' H', State (r-1) m c' M' H' ∧ m+1 ≤ n ∧ c'+M ≤ c+1 ∧ M' ≤ M ∧
      H + 2*m + 2 ≤ M + (if 2*(n+c) = M*n then 1 else 0) + 2*n + (if M' = M then H' else 0) := by
  have hb := h.basic
  obtain ⟨κ,_,T,h,hcon,hd,rfl,hx,hM,hH,hH0⟩ := h
  -- a vertex of maximum degree with few neighbors of maximum degree
  obtain ⟨v,hv,hnv⟩ : ∃ v, deg T v = M ∧ ((nb T v).filter fun j => deg T j = M).card + 1 ≤
      M + (if 2*(Fintype.card κ+c) = M*Fintype.card κ then 1 else 0) := by
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (univ.filter fun i => deg T i = M).card by rw [← hH] at hH0; exact hH0)
    by_cases hreg : ∀ i, deg T i = M
    · refine ⟨w,hreg w,?_⟩
      have h1 : 2*(Fintype.card κ+c) = M*Fintype.card κ := by
        rw [exc_eq,sum_congr rfl fun i _ => hreg i,sum_const,card_univ,smul_eq_mul] at hx
        push_cast at hx
        have : (2:ℤ)*(Fintype.card κ+c) = M*Fintype.card κ := by linarith
        exact_mod_cast this
      rw [if_pos h1]
      have := card_filter_le (nb T w) fun j => deg T j = M
      rw [← deg_eq,hreg w] at this
      omega
    · push Not at hreg
      obtain ⟨q,hq⟩ := hreg
      obtain ⟨i,hi,j,hj,hij⟩ := hcon (univ.filter fun i => deg T i = M) ⟨w,hw⟩
        ⟨q,fun hm => hq (mem_filter.mp hm).2⟩
      have hi' := (mem_filter.mp hi).2
      refine ⟨i,hi',?_⟩
      have hjM : ¬ deg T j = M := fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩)
      have hjn : j ∈ nb T i := mem_nb.mpr ⟨fun he => hjM (he ▸ hi'),hij⟩
      have := card_lt_card (filter_ssubset (p := fun j => deg T j = M).mpr ⟨j,hjn,hjM⟩)
      rw [← deg_eq,hi'] at this
      omega
  have hS : (univ \ univ.erase v).card = 1 := by
    rw [card_sdiff_of_subset (subset_univ _),card_erase_of_mem (mem_univ _)]
    have := h.size
    rw [← card_univ] at this
    omega
  have h1 := h.delete (univ.erase v) (by omega)
  rw [hS] at h1
  obtain ⟨C,hcl,h2,h3⟩ := h1.component
  have hdC := deg_closed hcl
  obtain ⟨m,c',M',H',ht,hm,hy,hM',hH'⟩ := tighten_state (by omega) hb.2.2.1 _ _ _ _ le_rfl h2 h3
    (fun i => (deg_sub_le _ i).trans ((deg_sub_le _ _).trans (hM _)))
  have h4 : exc (sub (sub T (univ.erase v)) C) ≤ exc (sub T (univ.erase v)) := by
    refine exc_closed hcl fun i _ => ?_
    have h5 : (nb T i.val).erase v ⊆ (nb T i.val).filter fun j => j ∈ univ.erase v := by
      intro j hj
      rw [mem_erase] at hj
      exact mem_filter.mpr ⟨hj.2,mem_erase.mpr ⟨hj.1,mem_univ _⟩⟩
    rw [deg_sub]
    have h6 := card_le_card h5
    have h7 := pred_card_le_card_erase (s := nb T i.val) (a := v)
    have h8 := hd i.val
    rw [deg_eq] at h8
    omega
  rw [exc_erase h.symm,hv,hx] at h4
  have h6 : Fintype.card ↥(univ.erase v) + 1 = Fintype.card κ := by
    rw [Fintype.card_coe,card_erase_of_mem (mem_univ _),card_univ]
    have := h.size
    omega
  have h5 : Fintype.card C ≤ Fintype.card ↥(univ.erase v) := by
    rw [Fintype.card_coe]
    exact card_le_univ C
  have c1 : cnt T M ≤ cnt (sub T (univ.erase v)) M +
      (insert v ((nb T v).filter fun j => deg T j = M)).card := by
    refine cnt_le (univ.erase v) _ _ fun i hi hiM => ?_
    rw [mem_insert,not_or] at hi
    have hie : i ∈ univ.erase v := mem_erase.mpr ⟨hi.1,mem_univ _⟩
    refine ⟨hie,?_⟩
    rw [deg_sub,filter_true_of_mem,← deg_eq,hiM]
    intro j hj
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    rintro rfl
    refine hi.2 (mem_filter.mpr ⟨mem_nb.mpr ⟨hi.1,?_⟩,hiM⟩)
    rw [h.symm]; exact (mem_nb.mp hj).2
  have c2 := card_insert_le v ((nb T v).filter fun j => deg T j = M)
  have c3 : cnt (sub T (univ.erase v)) M ≤ cnt (sub (sub T (univ.erase v)) C) M +
      (univ \ C).card := by
    refine cnt_le C _ _ fun i hi hiM => ?_
    have hiC : i ∈ C := by simpa using hi
    exact ⟨hiC,by rw [hdC]; exact hiM⟩
  have c4 : (univ \ C).card + Fintype.card C = Fintype.card ↥(univ.erase v) := by
    rw [Fintype.card_coe,← card_univ]
    exact card_sdiff_add_card_eq_card (subset_univ _)
  rw [hH] at c1
  exact ⟨m,c',M',H',ht,by omega,by omega,hM',by omega⟩

#print axioms State.step
end ContactProofs.PaperA
