/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Support
import ContactProofs.PaperA.LevelCount

/-! # Graphs of reduced matrices

`Reduced r G` says that `G` is the graph of the nonzero entries of a reduced matrix at level
`r`. The class is closed under relabeling, deletion of a vertex (one level less) and
elimination of a vertex of degree below `r-2`. -/

open Classical Matrix Finset
noncomputable section
namespace ContactProofs.PaperA

section reindex
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ} {T : Matrix ι ι ℝ}

theorem pair_submatrix (e : κ ≃ ι) (x y : κ → ℝ) :
    pair (T.submatrix e e) x y = pair T (x ∘ e.symm) (y ∘ e.symm) := by
  rw [pair_sum,pair_sum]
  refine Fintype.sum_equiv e _ _ fun i => Fintype.sum_equiv e _ _ fun j => ?_
  simp

theorem mulVec_submatrix (e : κ ≃ ι) (y : κ → ℝ) (i : κ) :
    (T.submatrix e e *ᵥ y) i = (T *ᵥ (y ∘ e.symm)) (e i) := by
  simp only [mulVec,dotProduct]
  exact Fintype.sum_equiv e _ _ fun j => by simp

theorem Level.reindex (h : Level r T) (e : κ ≃ ι) : Level r (T.submatrix e e) where
  symm i j := h.symm _ _
  off i j hij := h.off _ _ (e.injective.ne hij)
  one := by
    obtain ⟨l,hl,hp⟩ := h.one
    refine ⟨l ∘ e,fun i => hl _,fun u hu => ?_⟩
    rw [pair_submatrix]
    refine hp _ ?_
    rw [← hu]
    simp only [dotProduct]
    exact (Fintype.sum_equiv e _ _ fun j => by simp).symm
  neg := by
    obtain ⟨z,hz,hn⟩ := h.neg
    refine ⟨z ∘ e,fun i => hz _,?_⟩
    rw [pair_submatrix]
    convert hn using 2 <;> (funext i; simp)
  null := by
    have h1 := LinearMap.finrank_range_add_finrank_ker T.mulVecLin
    have h2 := LinearMap.finrank_range_add_finrank_ker (T.submatrix e e).mulVecLin
    have h3 : (T.submatrix e e).rank = T.rank := rank_submatrix T e e
    unfold Matrix.rank at h3
    rw [Module.finrank_pi] at h1 h2
    have := Fintype.card_congr e
    have := h.null
    omega
  sphere y hy h0 hs := by
    refine (h.sphere (y ∘ e.symm) (fun i => hy _) (fun he => h0 ?_) (fun i hi => ?_)).trans ?_
    · funext i
      have := congrFun he (e i)
      simpa using this
    · have := hs (e.symm i) hi
      rwa [mulVec_submatrix,e.apply_symm_apply] at this
    · refine Nat.add_le_add_right (le_of_eq ?_) 2
      refine (card_bij (fun i _ => e i) ?_ (fun _ _ _ _ h => e.injective h) ?_).symm
      · intro i hi
        simp only [mem_filter,mem_univ,true_and] at hi ⊢
        rwa [mulVec_submatrix] at hi
      · intro i hi
        refine ⟨e.symm i,?_,e.apply_symm_apply i⟩
        simp only [mem_filter,mem_univ,true_and] at hi ⊢
        rwa [mulVec_submatrix,e.apply_symm_apply]
end reindex

end ContactProofs.PaperA

namespace ContactProofs.Search
open PaperA
local instance (priority := 5000) eqFin (n : ℕ) : DecidableEq (Fin n) := fun a b => Classical.propDecidable (a = b)

variable {n m r : ℕ}

/-- `G` is the graph of a reduced matrix at level `r`. No condition below level three. -/
def Reduced (r : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  3 ≤ r → ∃ T : Matrix (Fin n) (Fin n) ℝ, Level r T ∧ ∀ i j, G.Adj i j ↔ i ≠ j ∧ T i j ≠ 0

/-- Neighbors and degree. -/
def nbr (G : SimpleGraph (Fin n)) (i : Fin n) : Finset (Fin n) := univ.filter fun j => G.Adj i j
def dg (G : SimpleGraph (Fin n)) (i : Fin n) : ℕ := (nbr G i).card
theorem mem_nbr {G : SimpleGraph (Fin n)} {i j : Fin n} : j ∈ nbr G i ↔ G.Adj i j := by simp [nbr]

/-- Sum of the degrees. -/
def tot (G : SimpleGraph (Fin n)) : ℕ := ∑ i, dg G i

/-- Deletion of `v`. -/
def del (G : SimpleGraph (Fin (n+1))) (v : Fin (n+1)) : SimpleGraph (Fin n) := G.comap v.succAbove

/-- Elimination of `v`: its neighbors become pairwise adjacent. -/
def elim (G : SimpleGraph (Fin (n+1))) (v : Fin (n+1)) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (G.Adj (v.succAbove i) (v.succAbove j) ∨
    (G.Adj (v.succAbove i) v ∧ G.Adj (v.succAbove j) v))
  symm := ⟨fun i j h => ⟨h.1.symm,h.2.imp (fun h => h.symm) fun h => ⟨h.2,h.1⟩⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

theorem Reduced.map {G : SimpleGraph (Fin n)} (h : Reduced r G) (e : Fin m ≃ Fin n) :
    Reduced r (G.comap e) := fun hr => by
  obtain ⟨T,hT,hG⟩ := h hr
  refine ⟨_,hT.reindex e,fun i j => ?_⟩
  rw [SimpleGraph.comap_adj,hG,e.injective.ne_iff]
  rfl

/-- The labels other than `v`. -/
def others (v : Fin (n+1)) : Fin n ≃ ↥(univ.erase v) :=
  Equiv.ofBijective (fun i => ⟨v.succAbove i,by simp [Fin.succAbove_ne]⟩) (by
    constructor
    · intro i j h
      exact Fin.succAbove_right_injective (Subtype.ext_iff.mp h)
    · rintro ⟨i,hi⟩
      obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq (mem_erase.mp hi).1
      exact ⟨j,Subtype.ext hj⟩)

theorem others_val (v : Fin (n+1)) (i : Fin n) : (others v i).val = v.succAbove i := rfl

theorem Reduced.del {G : SimpleGraph (Fin (n+1))} (h : Reduced (r+1) G) (v : Fin (n+1)) :
    Reduced r (del G v) := fun hr => by
  obtain ⟨T,hT,hG⟩ := h (by omega)
  have hc : (univ \ univ.erase v).card = 1 := by
    rw [card_sdiff_of_subset (subset_univ _),card_erase_of_mem (mem_univ _)]
    simp
  have h1 := hT.delete (univ.erase v) (by omega)
  rw [hc,Nat.add_sub_cancel] at h1
  refine ⟨_,h1.reindex (others v),fun i j => ?_⟩
  change G.Adj _ _ ↔ _
  rw [hG,(Fin.succAbove_right_injective).ne_iff]
  rfl

theorem dg_eq {G : SimpleGraph (Fin n)} {T : Matrix (Fin n) (Fin n) ℝ}
    (hG : ∀ i j, G.Adj i j ↔ i ≠ j ∧ T i j ≠ 0) (i : Fin n) : deg T i = dg G i := by
  unfold deg dg nbr
  congr 1
  ext j
  simp only [mem_filter,mem_univ,true_and,hG]
  rw [ne_comm]

theorem Reduced.elim {G : SimpleGraph (Fin (n+1))} (h : Reduced r G) (v : Fin (n+1))
    (hv : dg G v + 3 ≤ r) : Reduced r (elim G v) := fun hr => by
  obtain ⟨T,hT,hG⟩ := h hr
  have hp : 0 < T v v := by
    by_contra! hc
    have := hT.diag hc
    rw [dg_eq hG] at this
    omega
  refine ⟨_,(hT.pivot hp).reindex (others v),fun i j => ?_⟩
  change (i ≠ j ∧ (G.Adj _ _ ∨ (G.Adj _ _ ∧ G.Adj _ _))) ↔ i ≠ j ∧
    T (v.succAbove i) (v.succAbove j) - T (v.succAbove i) v * T v (v.succAbove j) / T v v ≠ 0
  refine and_congr_right fun hij => ?_
  have hs := (Fin.succAbove_right_injective (p := v)).ne hij
  have hi := Fin.succAbove_ne v i
  have hj := Fin.succAbove_ne v j
  have h1 := hT.off _ _ hs
  have h2 := hT.off _ _ hi
  have h3 := hT.off _ _ hj.symm
  rw [hG,hG,hG]
  simp only [hs,hi,hj,ne_eq,not_false_eq_true,true_and]
  rw [hT.symm (v.succAbove j) v]
  have h4 : 0 ≤ T (v.succAbove i) v * T v (v.succAbove j) / T v v :=
    div_nonneg (mul_nonneg_of_nonpos_of_nonpos h2 h3) hp.le
  constructor
  · rintro (h | ⟨ha,hb⟩) he
    · exact h (by linarith)
    · have : T (v.succAbove i) v * T v (v.succAbove j) / T v v = 0 := by linarith
      rw [div_eq_zero_iff] at this
      rcases this with h | h
      · exact (mul_ne_zero ha hb) h
      · exact hp.ne' h
  · intro he
    by_contra! hc
    obtain ⟨h5,h6⟩ := hc
    refine he ?_
    by_cases h7 : T (v.succAbove i) v = 0
    · rw [h5,h7]; simp
    · rw [h5,h6 h7]; simp

/-! ### The two parts of a kernel vector -/

/-- Closed neighborhood of a set. -/
def hull (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun x => x ∈ P ∨ ∃ p ∈ P, G.Adj x p

theorem mem_hull {G : SimpleGraph (Fin n)} {P : Finset (Fin n)} {x : Fin n} :
    x ∈ hull G P ↔ x ∈ P ∨ ∃ p ∈ P, G.Adj x p := by simp [hull]

/-- Every splitting of `P` is crossed by an edge. -/
def Whole (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) : Prop :=
  ∀ C ⊆ P, C.Nonempty → C ≠ P → ∃ i ∈ C, ∃ j ∈ P, j ∉ C ∧ G.Adj i j

theorem Whole.single {G : SimpleGraph (Fin n)} {P : Finset (Fin n)} (h : Whole G P) {w : Fin n}
    (hw : w ∈ P) : P = {w} ∨ ∃ u ∈ P, G.Adj w u := by
  by_cases he : ({w} : Finset (Fin n)) = P
  · exact Or.inl he.symm
  · obtain ⟨i,hi,j,hj,_,hij⟩ := h {w} (by simpa using hw) (singleton_nonempty _) he
    rw [mem_singleton] at hi
    subst i
    exact Or.inr ⟨j,hj,hij⟩

structure Pair (r : ℕ) (G : SimpleGraph (Fin n)) (P Q : Finset (Fin n)) : Prop where
  leftNe : P.Nonempty
  rightNe : Q.Nonempty
  disj : Disjoint P Q
  left : Whole G P
  right : Whole G Q
  out : ∀ x, x ∉ P → x ∉ Q → (x ∈ hull G P ↔ x ∈ hull G Q)
  size : (¬ Disjoint (hull G P) Q ∧ r + 1 ≤ (hull G P).card ∧ r + 1 ≤ (hull G Q).card) ∨
    (Disjoint (hull G P) Q ∧ Disjoint (hull G Q) P ∧ r + P.card ≤ (hull G P).card + 2 ∧
      r + Q.card ≤ (hull G Q).card + 2)

theorem Reduced.pair {G : SimpleGraph (Fin n)} (h : Reduced r G) (hr : 3 ≤ r) (Z : Finset (Fin n))
    (hZ : n + 1 ≤ Z.card + r) : ∃ P ⊆ Z, ∃ Q ⊆ Z, Pair r G P Q := by
  obtain ⟨T,hT,hG⟩ := h hr
  obtain ⟨P,hP,Q,hQ,t⟩ := hT.twins Z (by simpa using hZ)
  have hull_eq (A : Finset (Fin n)) : hull G A = A ∪ bd T A := by
    ext x
    rw [mem_hull,mem_union,mem_bd]
    constructor
    · rintro (h | ⟨p,hp,h⟩)
      · exact Or.inl h
      · by_cases hx : x ∈ A
        · exact Or.inl hx
        · exact Or.inr ⟨hx,p,hp,((hG _ _).mp h.symm).2⟩
    · rintro (h | ⟨hx,p,hp,h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨p,hp,((hG _ _).mpr ⟨fun e => hx (by rw [← e]; exact hp),h⟩).symm⟩
  have hd (A : Finset (Fin n)) : Disjoint A (bd T A) :=
    disjoint_left.mpr fun i hi hi' => (mem_bd.mp hi').1 hi
  have tied (A : Finset (Fin n)) (hA : Tied T A) : Whole G A := by
    intro C hC h0 hne
    obtain ⟨i,hi,j,hj,hij,hT'⟩ := hA C hC h0 hne
    exact ⟨i,hi,j,hj,hij,(hG _ _).mpr ⟨fun e => hij (by rw [← e]; exact hi),hT'⟩⟩
  have meets (A B : Finset (Fin n)) (hAB : Disjoint A B) :
      Disjoint (hull G A) B ↔ ∀ p ∈ A, ∀ q ∈ B, T p q = 0 := by
    rw [disjoint_left]
    constructor
    · intro h p hp q hq
      by_contra hT'
      refine h (mem_hull.mpr (Or.inr ⟨p,hp,((hG _ _).mpr ⟨?_,hT'⟩).symm⟩)) hq
      rintro rfl
      exact disjoint_left.mp hAB hp hq
    · intro h x hx hxB
      rcases mem_hull.mp hx with hx | ⟨p,hp,hx⟩
      · exact disjoint_left.mp hAB hx hxB
      · exact ((hG _ _).mp hx.symm).2 (h p hp x hxB)
  refine ⟨P,hP,Q,hQ,t.leftNe,t.rightNe,t.disj,tied P t.left,tied Q t.right,fun x h1 h2 => ?_,?_⟩
  · have := t.out x h1 h2
    have key (A : Finset (Fin n)) (hx : x ∉ A) : x ∈ hull G A ↔ ∃ p ∈ A, T x p ≠ 0 := by
      rw [mem_hull]
      simp only [hx,false_or,hG]
      exact exists_congr fun p => and_congr_right fun hp =>
        and_iff_right (fun e : x = p => hx (by rw [e]; exact hp))
    rw [key P h1,key Q h2]
    exact this
  · rcases t.size with ⟨⟨p,hp,q,hq,h⟩,h1,h2⟩ | ⟨h0,h1,h2⟩
    · left
      rw [hull_eq,hull_eq]
      refine ⟨fun hc => ?_,h1,h2⟩
      rw [← hull_eq,meets P Q t.disj] at hc
      exact h (hc p hp q hq)
    · right
      refine ⟨(meets P Q t.disj).mpr h0,(meets Q P t.disj.symm).mpr fun q hq p hp => ?_,?_,?_⟩
      · rw [hT.symm]; exact h0 p hp q hq
      · rw [hull_eq,card_union_of_disjoint (hd P)]; omega
      · rw [hull_eq,card_union_of_disjoint (hd Q)]; omega

theorem Reduced.size {G : SimpleGraph (Fin n)} (h : Reduced r G) (hr : 3 ≤ r) : r + 1 ≤ n := by
  obtain ⟨T,hT,_⟩ := h hr
  simpa using hT.size

/-! ### Counting degrees -/

theorem dg_del (G : SimpleGraph (Fin (n+1))) (v : Fin (n+1)) (i : Fin n) :
    dg (del G v) i + (if G.Adj v (v.succAbove i) then 1 else 0) = dg G (v.succAbove i) := by
  unfold dg nbr
  rw [card_filter,card_filter,Fin.sum_univ_succAbove _ v,add_comm]
  congr 1
  simp only [G.adj_comm]

theorem dg_sum (G : SimpleGraph (Fin (n+1))) (v : Fin (n+1)) :
    ∑ i, (if G.Adj v (v.succAbove i) then 1 else 0) = dg G v := by
  unfold dg nbr
  rw [card_filter,Fin.sum_univ_succAbove _ v]
  simp

theorem tot_del (G : SimpleGraph (Fin (n+1))) (v : Fin (n+1)) :
    tot (del G v) + 2 * dg G v = tot G := by
  unfold tot
  rw [Fin.sum_univ_succAbove _ v,← sum_congr rfl fun i _ => dg_del G v i,sum_add_distrib,dg_sum]
  omega

/-- The degree in the graph after an elimination. -/
theorem dg_elim (G : SimpleGraph (Fin (n+1))) (v : Fin (n+1)) (i : Fin n) :
    dg (elim G v) i + (if G.Adj v (v.succAbove i) then 2 else 0) ≤
      dg G (v.succAbove i) + (if G.Adj v (v.succAbove i) then dg G v else 0) ∧
    dg G (v.succAbove i) ≤ dg (elim G v) i + (if G.Adj v (v.succAbove i) then 1 else 0) := by
  have hsum : dg G v = ((univ.filter fun j : Fin n => G.Adj v (v.succAbove j))).card := by
    rw [← dg_sum,card_filter]
  by_cases h : G.Adj v (v.succAbove i)
  · simp only [h,if_true]
    have h1 := dg_del G v i
    simp only [h,if_true] at h1
    have hs : nbr (elim G v) i ⊆ nbr (del G v) i ∪
        (univ.filter fun j : Fin n => G.Adj v (v.succAbove j)).erase i := by
      intro j hj
      obtain ⟨h2,h3⟩ := mem_nbr.mp hj
      rcases h3 with h3 | h3
      · exact mem_union_left _ (mem_nbr.mpr h3)
      · exact mem_union_right _ (mem_erase.mpr ⟨h2.symm,by simpa using h3.2.symm⟩)
    have hs' : nbr (del G v) i ⊆ nbr (elim G v) i := by
      intro j hj
      have := mem_nbr.mp hj
      exact mem_nbr.mpr ⟨this.ne,Or.inl this⟩
    have h2 := (card_le_card hs).trans (card_union_le _ _)
    rw [card_erase_of_mem (by simpa using h),← hsum] at h2
    have h3 := card_le_card hs'
    have h4 : 1 ≤ dg G v := by
      rw [hsum]; exact card_pos.mpr ⟨i,by simpa using h⟩
    unfold dg at *
    omega
  · simp only [h,if_false,add_zero]
    have h1 := dg_del G v i
    simp only [h,if_false,add_zero] at h1
    have : nbr (elim G v) i = nbr (del G v) i := by
      ext j
      rw [mem_nbr,mem_nbr]
      constructor
      · rintro ⟨h2,h3 | h3⟩
        · exact h3
        · exact absurd h3.1.symm h
      · intro h2
        exact ⟨h2.ne,Or.inl h2⟩
    unfold dg at *
    rw [this]
    omega

/-- The potential `∑ max(d,2c-d)`. -/
def pot (c : ℕ) (G : SimpleGraph (Fin n)) : ℕ := ∑ i, (dg G i + 2 * (c - dg G i))

theorem pot_elim {c : ℕ} (G : SimpleGraph (Fin (n+1))) (v : Fin (n+1)) (h3 : dg G v ≤ 3)
    (hc : dg G v ≤ c) : pot c (elim G v) ≤ pot c G := by
  unfold pot
  rw [Fin.sum_univ_succAbove _ v]
  have h (i : Fin n) : dg (elim G v) i + 2 * (c - dg (elim G v) i) ≤
      (dg G (v.succAbove i) + 2 * (c - dg G (v.succAbove i))) +
        (if G.Adj v (v.succAbove i) then 1 else 0) := by
    obtain ⟨h1,h2⟩ := dg_elim G v i
    split_ifs at h1 h2 ⊢ <;> omega
  refine (sum_le_sum fun i _ => h i).trans ?_
  rw [sum_add_distrib,dg_sum]
  omega

theorem pot_eq {c : ℕ} {G : SimpleGraph (Fin n)} (h : ∀ i, c ≤ dg G i) : pot c G = tot G := by
  unfold pot tot
  exact sum_congr rfl fun i _ => by have := h i; omega

theorem tot_pot (c : ℕ) (G : SimpleGraph (Fin n)) : tot G ≤ pot c G :=
  sum_le_sum fun i _ => by omega

/-! ### Relabeling -/

theorem dg_map (G : SimpleGraph (Fin n)) (e : Fin m ≃ Fin n) (i : Fin m) :
    dg (G.comap e) i = dg G (e i) := by
  unfold dg
  refine card_bij (fun j _ => e j) (fun j hj => ?_) (fun _ _ _ _ h => e.injective h) fun j hj => ?_
  · have := mem_nbr.mp hj
    exact mem_nbr.mpr this
  · refine ⟨e.symm j,mem_nbr.mpr ?_,e.apply_symm_apply j⟩
    rw [SimpleGraph.comap_adj,e.apply_symm_apply]
    exact mem_nbr.mp hj

theorem pot_map (c : ℕ) (G : SimpleGraph (Fin n)) (e : Fin m ≃ Fin n) :
    pot c (G.comap e) = pot c G :=
  Fintype.sum_equiv e _ _ fun i => by rw [dg_map]

theorem tot_map (G : SimpleGraph (Fin n)) (e : Fin m ≃ Fin n) : tot (G.comap e) = tot G :=
  Fintype.sum_equiv e _ _ fun i => dg_map G e i

/-! ### Eliminations in a row -/

/-- Graphs that arise from `G₀` by eliminating vertices of degree at most three. -/
inductive Reach (G₀ : SimpleGraph (Fin m)) : (n : ℕ) → SimpleGraph (Fin n) → Prop
  | refl : Reach G₀ m G₀
  | step {n : ℕ} {G : SimpleGraph (Fin (n+1))} (h : Reach G₀ (n+1) G) (v : Fin (n+1))
      (hv : dg G v ≤ 3) : Reach G₀ n (elim G v)

theorem Reach.pot {G₀ : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)} (h : Reach G₀ n G) {c : ℕ}
    (hc : 3 ≤ c) : pot c G ≤ pot c G₀ := by
  induction h with
  | refl => exact le_rfl
  | step h v hv ih => exact (pot_elim _ v hv (hv.trans hc)).trans ih

theorem Reach.le {G₀ : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)} (h : Reach G₀ n G) :
    n ≤ m := by
  induction h with
  | refl => exact le_rfl
  | step h v hv ih => omega

theorem Reach.reduced {G₀ : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)} (h : Reach G₀ n G)
    (hr : 6 ≤ r) (h₀ : Reduced r G₀) : Reduced r G := by
  induction h with
  | refl => exact h₀
  | step h v hv ih => exact ih.elim v (by omega)

theorem Reach.trans {k : ℕ} {G₀ : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)}
    {H : SimpleGraph (Fin k)} (h : Reach G₀ n G) (h' : Reach G k H) : Reach G₀ k H := by
  induction h' with
  | refl => exact h
  | step _ v hv ih => exact ih.step v hv

/-- Eliminate until every degree is at least four. -/
theorem finish : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), ∃ k H, Reach G k H ∧ (∀ i, 4 ≤ dg H i) ∧
    ((∃ i, dg G i ≤ 3) → k < n)
  | 0, G => ⟨0,G,.refl,fun i => i.elim0,fun ⟨i,_⟩ => i.elim0⟩
  | n+1, G => by
    by_cases h : ∃ v, dg G v ≤ 3
    · obtain ⟨v,hv⟩ := h
      obtain ⟨k,H,h1,h2,_⟩ := finish n (elim G v)
      exact ⟨k,H,(Reach.refl.step v hv).trans h1,h2,fun _ => Nat.lt_succ_of_le h1.le⟩
    · push Not at h
      exact ⟨n+1,G,.refl,fun i => h i,fun ⟨i,hi⟩ => absurd hi (not_le.mpr (h i))⟩

end ContactProofs.Search
