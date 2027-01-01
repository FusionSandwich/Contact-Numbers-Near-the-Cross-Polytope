/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.ShortMotif

/-! # Covers of connected graphs, and deletions that leave a weak set -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA.Tol

section graphs
variable {ι : Type*} [Fintype ι] {G : SimpleGraph ι}

/-- An orientation of the edges. -/
def Orients (G : SimpleGraph ι) (D : ι → ι → Prop) : Prop :=
  (∀ i j, D i j → G.Adj i j) ∧ ∀ i j, G.Adj i j → (D i j ↔ ¬ D j i)

def outdeg (D : ι → ι → Prop) (i : ι) : ℕ := (univ.filter fun j => D i j).card

theorem exists_orientation (G : SimpleGraph ι) : ∃ D, Orients G D := by
  let e := Fintype.equivFin ι
  refine ⟨fun i j => G.Adj i j ∧ e i < e j,fun i j h => h.1,fun i j h => ?_⟩
  have hne : e i ≠ e j := fun he => h.ne (e.injective he)
  simp only [h, h.symm, true_and, not_lt]
  exact ⟨le_of_lt,fun h' => lt_of_le_of_ne h' hne⟩

/-- Reversal of one edge changes the parity of the outdegree at its two ends only. -/
theorem reverse_edge {D : ι → ι → Prop} (hD : Orients G D) {x y : ι} (h : G.Adj x y) :
    ∃ D', Orients G D' ∧ ∀ i, (outdeg D' i : ZMod 2) =
      outdeg D i + (if i = x then 1 else 0) + (if i = y then 1 else 0) := by
  wlog hxy : D x y generalizing x y
  · have hyx : D y x := by
      by_contra hc
      exact hxy ((hD.2 x y h).mpr hc)
    obtain ⟨D',h1,h2⟩ := this h.symm hyx
    exact ⟨D',h1,fun i => by rw [h2]; ring⟩
  have hnyx : ¬ D y x := (hD.2 x y h).mp hxy
  obtain ⟨D',hD'⟩ : ∃ D' : ι → ι → Prop, ∀ i j, D' i j ↔ (D i j ∧ ¬ (i = x ∧ j = y)) ∨ (i = y ∧ j = x) :=
    ⟨_,fun _ _ => Iff.rfl⟩
  have hne := h.ne
  refine ⟨D',⟨?_,?_⟩,?_⟩
  · intro i j hij
    rcases (hD' i j).mp hij with ⟨h1,_⟩ | ⟨rfl,rfl⟩
    · exact hD.1 i j h1
    · exact h.symm
  · intro i j hij
    have h1 := hD.2 i j hij
    rw [hD', hD']
    by_cases a1 : i = x <;> by_cases a2 : j = y <;> by_cases a3 : i = y <;> by_cases a4 : j = x <;>
      subst_vars <;> simp_all
  · intro i
    by_cases h1 : i = x
    · subst h1
      have h2 : univ.filter (fun j => D i j) = insert y (univ.filter fun j => D' i j) := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_insert, hD']
        by_cases hj : j = y
        · subst hj; simp [hxy]
        · simp [hj, hne]
      have h3 : y ∉ univ.filter (fun j => D' i j) := by simp [hD', hne]
      have h4 : outdeg D i = outdeg D' i + 1 := by
        unfold outdeg; rw [h2, card_insert_of_notMem h3]
      rw [if_pos rfl, if_neg hne, h4]
      push_cast
      have : (1:ZMod 2) + 1 = 0 := by decide
      linear_combination -this
    · by_cases h2 : i = y
      · subst h2
        have h3 : univ.filter (fun j => D' i j) = insert x (univ.filter fun j => D i j) := by
          ext j
          simp only [mem_filter, mem_univ, true_and, mem_insert, hD']
          by_cases hj : j = x
          · subst hj; simp
          · simp [hj, h1]
        have h4 : x ∉ univ.filter (fun j => D i j) := by simpa using hnyx
        have h5 : outdeg D' i = outdeg D i + 1 := by
          unfold outdeg; rw [h3, card_insert_of_notMem h4]
        rw [if_neg h1, if_pos rfl, h5]
        push_cast; ring
      · have h3 : outdeg D' i = outdeg D i := by
          unfold outdeg
          congr 1
          ext j
          simp [hD', h1, h2]
        rw [if_neg h1, if_neg h2, h3]; ring

theorem reverse_walk {x y : ι} (w : G.Walk x y) : ∀ {D : ι → ι → Prop}, Orients G D →
    ∃ D', Orients G D' ∧ ∀ i, (outdeg D' i : ZMod 2) =
      outdeg D i + (if i = x then 1 else 0) + (if i = y then 1 else 0) := by
  have two : ∀ a : ZMod 2, a + a = 0 := by decide
  induction w with
  | nil =>
    intro D hD
    exact ⟨D,hD,fun i => by rw [add_assoc, two, add_zero]⟩
  | @cons u v t h w ih =>
    intro D hD
    obtain ⟨D1,h1,h2⟩ := ih hD
    obtain ⟨D2,h3,h4⟩ := reverse_edge h1 h
    refine ⟨D2,h3,fun i => ?_⟩
    rw [h4, h2]
    linear_combination two (if i = v then 1 else 0)

/-- A connected component with `k` edges has a vertex cover with at most `(k+1)/2` elements. The
sum of the degrees is `2k`. -/
theorem component_cover (G : SimpleGraph ι) (K : G.ConnectedComponent) :
    ∃ C : Finset ι, (∀ i j, G.Adj i j → G.connectedComponentMk i = K → i ∈ C ∨ j ∈ C) ∧
      4 * C.card ≤ (∑ i ∈ univ.filter (fun i => G.connectedComponentMk i = K), G.degree i) + 2 := by
  let V := univ.filter fun i => G.connectedComponentMk i = K
  let odd : (ι → ι → Prop) → Finset ι := fun D => V.filter fun i => (outdeg D i : ZMod 2) = 1
  have hset : ∃ m, ∃ D, Orients G D ∧ (odd D).card = m := by
    obtain ⟨D,hD⟩ := exists_orientation G
    exact ⟨_,D,hD,rfl⟩
  obtain ⟨D,hD,hm⟩ := Nat.find_spec hset
  have hmin : ∀ D', Orients G D' → (odd D).card ≤ (odd D').card := fun D' hD' => by
    rw [hm]; exact Nat.find_min' hset ⟨D',hD',rfl⟩
  have two : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have hodd : (odd D).card ≤ 1 := by
    by_contra! hx
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hx
    obtain ⟨a1,a2⟩ := mem_filter.mp ha
    obtain ⟨b1,b2⟩ := mem_filter.mp hb
    have hr : G.Reachable a b := SimpleGraph.ConnectedComponent.exact
      ((mem_filter.mp a1).2.trans (mem_filter.mp b1).2.symm)
    obtain ⟨w⟩ := hr
    obtain ⟨D',h1,h2⟩ := reverse_walk w hD
    have h3 : odd D' ⊂ odd D := by
      refine ⟨fun i hi => ?_,fun hs => ?_⟩
      · obtain ⟨h4,h5⟩ := mem_filter.mp hi
        by_cases hia : i = a
        · exact hia ▸ ha
        by_cases hib : i = b
        · exact hib ▸ hb
        rw [h2, if_neg hia, if_neg hib, add_zero, add_zero] at h5
        exact mem_filter.mpr ⟨h4,h5⟩
      · have h4 := (mem_filter.mp (hs ha)).2
        rw [h2, if_pos rfl, if_neg hab, a2] at h4
        exact absurd h4 (by decide)
    exact absurd (hmin D' h1) (not_le.mpr (card_lt_card h3))
  let C := V.filter fun i => 0 < outdeg D i
  refine ⟨C,?_,?_⟩
  · intro i j hij hK
    have hjK : G.connectedComponentMk j = K :=
      (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hij).symm.trans hK
    by_cases h : D i j
    · exact Or.inl (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hK⟩,
        card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩⟩⟩)
    · have h' : D j i := by
        by_contra hc
        exact h ((hD.2 i j hij).mpr hc)
      exact Or.inr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hjK⟩,
        card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h'⟩⟩⟩)
  · have h1 : 2 * C.card ≤ (∑ i ∈ V, outdeg D i) + (odd D).card := by
      rw [card_filter, card_filter, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      by_cases h0 : 0 < outdeg D i
      · rw [if_pos h0]
        by_cases h2 : outdeg D i = 1
        · simp [h2]
        · omega
      · rw [if_neg h0]; omega
    have h2 : ∑ i ∈ V, G.degree i = 2 * ∑ i ∈ V, outdeg D i := by
      have hin : ∀ i, G.degree i = outdeg D i + (univ.filter fun j => D j i).card := by
        intro i
        rw [← SimpleGraph.card_neighborFinset_eq_degree, outdeg, ← card_union_of_disjoint]
        · congr 1
          ext j
          simp only [SimpleGraph.mem_neighborFinset, mem_union, mem_filter, mem_univ, true_and]
          constructor
          · intro h
            by_cases h' : D i j
            · exact Or.inl h'
            · right
              by_contra hc
              exact h' ((hD.2 i j h).mpr hc)
          · rintro (h | h)
            · exact hD.1 i j h
            · exact (hD.1 j i h).symm
        · rw [disjoint_left]
          intro j h3 h4
          have h5 := (mem_filter.mp h3).2
          have h6 := (mem_filter.mp h4).2
          exact (hD.2 i j (hD.1 i j h5)).mp h5 h6
      have hswap : ∑ i ∈ V, (univ.filter fun j => D j i).card = ∑ i ∈ V, outdeg D i := by
        have key : ∀ i j, D i j → (i ∈ V ↔ j ∈ V) := fun i j h => by
          have := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj (hD.1 i j h)
          simp only [V, mem_filter, mem_univ, true_and, this]
        have a1 : ∀ i ∈ V, (univ.filter fun j => D j i).card = ∑ j ∈ V, if D j i then 1 else 0 := by
          intro i hi
          rw [← card_filter]
          congr 1
          ext j
          simp only [mem_filter, mem_univ, true_and]
          exact ⟨fun h => ⟨(key j i h).mpr hi,h⟩,fun h => h.2⟩
        have a2 : ∀ i ∈ V, outdeg D i = ∑ j ∈ V, if D i j then 1 else 0 := by
          intro i hi
          rw [← card_filter, outdeg]
          congr 1
          ext j
          simp only [mem_filter, mem_univ, true_and]
          exact ⟨fun h => ⟨(key i j h).mp hi,h⟩,fun h => h.2⟩
        rw [sum_congr rfl a1, sum_congr rfl a2, sum_comm]
      simp only [hin, sum_add_distrib]
      rw [hswap]; ring
    have h3 : ∑ i ∈ univ.filter (fun i => G.connectedComponentMk i = K), G.degree i =
        2 * ∑ i ∈ V, outdeg D i := h2
    rw [h3]
    omega

/-- A connected component with `k` edges has at most `k + 1` vertices. -/
theorem component_card (G : SimpleGraph ι) (K : G.ConnectedComponent) :
    2 * (univ.filter fun i => G.connectedComponentMk i = K).card ≤
      (∑ i ∈ univ.filter (fun i => G.connectedComponentMk i = K), G.degree i) + 2 := by
  let V := univ.filter fun i => G.connectedComponentMk i = K
  obtain ⟨r,hr⟩ := K.exists_rep
  have hreach : ∀ i ∈ V, G.Reachable i r := fun i hi =>
    SimpleGraph.ConnectedComponent.exact ((mem_filter.mp hi).2.trans hr.symm)
  have hpar : ∀ i ∈ V.erase r, ∃ j, G.Adj i j ∧ G.dist j r < G.dist i r := by
    intro i hi
    obtain ⟨h1,h2⟩ := mem_erase.mp hi
    obtain ⟨w,hw⟩ := (hreach i h2).exists_walk_length_eq_dist
    cases w with
    | nil => exact absurd rfl h1
    | cons h w' =>
      refine ⟨_,h,?_⟩
      rw [← hw, SimpleGraph.Walk.length_cons]
      exact Nat.lt_succ_of_le (SimpleGraph.dist_le w')
  choose! f hf1 hf2 using hpar
  have hrV : r ∈ V := mem_filter.mpr ⟨mem_univ _,hr⟩
  have key : ∀ i ∈ V, ∀ j, G.Adj i j → j ∈ V := fun i hi j h => by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [← SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h]
    exact (mem_filter.mp hi).2
  let P := (V ×ˢ V).filter fun a => G.Adj a.1 a.2
  have hP : P.card = ∑ i ∈ V, G.degree i := by
    rw [card_filter, sum_product]
    refine sum_congr rfl fun i hi => ?_
    rw [← card_filter, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext j
    simp only [mem_filter, SimpleGraph.mem_neighborFinset]
    exact ⟨fun h => h.2,fun h => ⟨key i hi j h,h⟩⟩
  have hsub : (V.erase r).image (fun i => (i,f i)) ∪ (V.erase r).image (fun i => (f i,i)) ⊆ P := by
    intro a ha
    rcases mem_union.mp ha with ha | ha
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      have h1 := mem_of_mem_erase hi
      exact mem_filter.mpr ⟨mem_product.mpr ⟨h1,key i h1 _ (hf1 i hi)⟩,hf1 i hi⟩
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      have h1 := mem_of_mem_erase hi
      exact mem_filter.mpr ⟨mem_product.mpr ⟨key i h1 _ (hf1 i hi),h1⟩,(hf1 i hi).symm⟩
  have hle := card_le_card hsub
  rw [card_union_of_disjoint, card_image_of_injective _ fun a b h => (Prod.mk.inj h).1,
    card_image_of_injective _ fun a b h => (Prod.mk.inj h).2, hP, card_erase_of_mem hrV] at hle
  · have : ∑ i ∈ V, G.degree i = ∑ i ∈ univ.filter (fun i => G.connectedComponentMk i = K), G.degree i := rfl
    rw [← this]
    change 2 * V.card ≤ _
    have := card_pos.mpr ⟨r,hrV⟩
    omega
  · rw [disjoint_left]
    intro a h1 h2
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h1
    obtain ⟨j,hj,he⟩ := mem_image.mp h2
    simp only [Prod.mk.injEq] at he
    have a1 := hf2 i hi
    have a2 := hf2 j hj
    rw [he.1] at a2
    rw [← he.2] at a1
    exact lt_asymm a1 a2

end graphs

#print axioms component_cover
#print axioms component_card

end ContactProofs.PaperA.Tol
