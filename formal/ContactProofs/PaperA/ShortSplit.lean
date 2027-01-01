/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.RobustOne

/-! # A large weak set among `2d+2` points -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA.Tol

variable {ι : Type*} [Fintype ι] {d : ℕ} {δ : ℝ} {p : ι → E d} {Y A B : Finset ι}

theorem nb_mono (h : A ⊆ B) (i : ι) : nb δ p A i ⊆ nb δ p B i :=
  fun _ hj => mem_nb.mpr ⟨h (mem_nb.mp hj).1,(mem_nb.mp hj).2⟩

theorem nb_union (h : Disjoint A B) (i : ι) :
    (nb δ p (A ∪ B) i).card = (nb δ p A i).card + (nb δ p B i).card := by
  rw [← card_union_of_disjoint]
  · congr 1
    ext j
    simp only [mem_nb, mem_union]; tauto
  · rw [disjoint_left] at h ⊢
    exact fun j h1 h2 => h (mem_nb.mp h1).1 (mem_nb.mp h2).1

theorem weak_of_closed (h0 : 0 < δ) (hp : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j))
    (hn : 2 < Fintype.card ι) (hnδ : Fintype.card ι * δ < 1) (hY : d + 12 ≤ Y.card)
    (h : ∀ x ∈ Y, ∃ S : Finset ι, x ∈ S ∧ S.card ≤ 10 ∧ ∀ y ∈ S, ∀ z ∈ nb δ p Y y, z ∈ S) :
    Weak δ p Y := by
  by_contra hw
  obtain ⟨K,hK⟩ := strong_component h0 hp hn hnδ hw
  obtain ⟨x,hx⟩ := K.exists_rep
  have h' : ∃ S : Finset ι, x ∈ S ∧ S.card ≤ 10 ∧
      ∀ y ∈ S, ∀ z, (missing δ p Y).Adj y z → z ∈ S := by
    by_cases hxY : x ∈ Y
    · obtain ⟨S,h1,h2,h3⟩ := h x hxY
      exact ⟨S,h1,h2,fun y hy z hz => h3 y hy z (mem_nb.mpr ⟨hz.2.2.1,hz.1,hz.2.2.2⟩)⟩
    · refine ⟨{x},mem_singleton_self x,by simp,fun y hy z hz => ?_⟩
      rw [mem_singleton.mp hy] at hz
      exact absurd hz.2.1 hxY
  obtain ⟨S,h1,h2,h3⟩ := h'
  have key : ∀ i j, (missing δ p Y).Walk i j → i ∈ S → j ∈ S := by
    intro i j w
    induction w with
    | nil => exact id
    | cons ha _ ih => exact fun hi => ih (h3 _ hi _ ha)
  have := hK S fun i j _ hi => by
    obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact (hx.trans hi.symm)
    exact Or.inl (key _ _ w h1)
  omega

theorem move (hAB : Disjoint A B) {a : ι} (ha : a ∈ A) (h2 : 2 ≤ (nb δ p A a).card)
    (h3 : (nb δ p (A ∪ B) a).card ≤ 3) :
    e2 δ p (A.erase a) + e2 δ p (insert a B) < e2 δ p A + e2 δ p B := by
  have haB : a ∉ B := disjoint_left.mp hAB ha
  have h4 := e2_erase (δ := δ) (p := p) ha
  have h5 := e2_erase (δ := δ) (p := p) (mem_insert_self a B)
  rw [erase_insert haB] at h5
  have h6 : nb δ p (insert a B) a = nb δ p B a := by
    ext j
    simp only [mem_nb, mem_insert]
    constructor
    · rintro ⟨rfl | h,h7,h8⟩
      · exact absurd rfl h7
      · exact ⟨h,h7,h8⟩
    · rintro ⟨h,h7⟩
      exact ⟨Or.inr h,h7⟩
  rw [h6] at h5
  rw [nb_union hAB] at h3
  omega

/-- A set where every point misses at most three splits into two parts where every point misses
at most one. -/
theorem split (h : ∀ i ∈ Y, (nb δ p Y i).card ≤ 3) :
    ∃ A B, Disjoint A B ∧ A ∪ B = Y ∧ B.card ≤ A.card ∧
      (∀ i ∈ A, (nb δ p A i).card ≤ 1) ∧ ∀ i ∈ B, (nb δ p B i).card ≤ 1 := by
  obtain ⟨A,hA,hmin⟩ := exists_min_image Y.powerset
    (fun A => e2 δ p A + e2 δ p (Y \ A)) ⟨Y,mem_powerset_self Y⟩
  have hAY := mem_powerset.mp hA
  have hdis : Disjoint A (Y \ A) := disjoint_sdiff
  have hun : A ∪ (Y \ A) = Y := union_sdiff_of_subset hAY
  have h1 : ∀ i ∈ A, (nb δ p A i).card ≤ 1 := by
    intro i hi
    by_contra! hx
    have h2 := move hdis hi hx (by rw [hun]; exact h i (hAY hi))
    have h3 := hmin (A.erase i) (mem_powerset.mpr ((erase_subset _ _).trans hAY))
    have h4 : Y \ A.erase i = insert i (Y \ A) := by
      ext j
      simp only [mem_sdiff, mem_erase, mem_insert]
      by_cases hj : j = i
      · subst hj; simp [hAY hi]
      · simp [hj]
    simp only [h4] at h3
    omega
  have h2 : ∀ i ∈ Y \ A, (nb δ p (Y \ A) i).card ≤ 1 := by
    intro i hi
    obtain ⟨hiY,hiA⟩ := mem_sdiff.mp hi
    by_contra! hx
    have h2 := move hdis.symm hi hx (by rw [union_comm, hun]; exact h i hiY)
    have h3 := hmin (insert i A) (mem_powerset.mpr (insert_subset hiY hAY))
    have h4 : Y \ insert i A = (Y \ A).erase i := by
      ext j
      simp only [mem_sdiff, mem_erase, mem_insert]; tauto
    simp only [h4] at h3
    omega
  rcases le_total (Y \ A).card A.card with h3 | h3
  · exact ⟨A,Y \ A,hdis,hun,h3,h1,h2⟩
  · exact ⟨Y \ A,A,hdis.symm,by rw [union_comm, hun],h3,h2,h1⟩

/-- Greedy choice of points with no conflicts. -/
theorem greedy {R : ι → ι → Prop} (hrefl : ∀ i, R i i) (hs : ∀ i j, R i j → R j i)
    (hr : ∀ b ∈ B, (B.filter (R b)).card ≤ 10) :
    ∀ k, 10*k < B.card + 10 → ∃ B' ⊆ B, B'.card = k ∧ ∀ i ∈ B', ∀ j ∈ B', R i j → i = j := by
  intro k
  induction k with
  | zero => exact fun _ => ⟨∅,empty_subset _,rfl,by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨B',h1,h2,h3⟩ := ih (by omega)
    have h4 : (B'.biUnion fun b => B.filter (R b)).card ≤ k*10 := by
      rw [← h2]
      exact card_biUnion_le_card_mul _ _ _ fun b hb => hr b (h1 hb)
    have h5 : (B \ (B'.biUnion fun b => B.filter (R b))).Nonempty := by
      rw [← card_pos]
      have := le_card_sdiff (B'.biUnion fun b => B.filter (R b)) B
      omega
    obtain ⟨b,hb⟩ := h5
    obtain ⟨hb,hb2⟩ := mem_sdiff.mp hb
    have h6 : ∀ i ∈ B', ¬ R i b := fun i hi hR =>
      hb2 (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hb,hR⟩⟩)
    have hb1 : b ∉ B' := fun h => h6 b h (hrefl b)
    refine ⟨insert b B',insert_subset hb h1,by rw [card_insert_of_notMem hb1, h2],?_⟩
    intro i hi j hj hR
    rcases mem_insert.mp hi with hi | hi <;> rcases mem_insert.mp hj with hj | hj
    · rw [hi, hj]
    · rw [hi] at hR; exact absurd (hs _ _ hR) (h6 j hj)
    · rw [hj] at hR; exact absurd hR (h6 i hi)
    · exact h3 i hi j hj hR

/-- Two points are linked if there is a path of at most three missing pairs between them whose
inner points lie in `A`. -/
def Linked (δ : ℝ) (p : ι → E d) (Y A : Finset ι) (b c : ι) : Prop :=
  b = c ∨ (b ∈ Y ∧ c ∈ nb δ p Y b) ∨ (b ∈ Y ∧ ∃ a ∈ nb δ p A b, c ∈ nb δ p Y a) ∨
    (b ∈ Y ∧ ∃ a ∈ nb δ p A b, ∃ a' ∈ nb δ p A a, c ∈ nb δ p Y a')

theorem linked_symm (hA : A ⊆ Y) {b c : ι} (h : Linked δ p Y A b c) : Linked δ p Y A c b := by
  have inA : ∀ {i j : ι}, i ∈ A → j ∈ nb δ p Y i → i ∈ nb δ p A j := fun hi hj => by
    have := mem_nb.mp (nb_symm (hA hi) hj)
    exact mem_nb.mpr ⟨hi,this.2⟩
  rcases h with rfl | ⟨hb,h⟩ | ⟨hb,a,ha,h⟩ | ⟨hb,a,ha,a',ha',h⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨(mem_nb.mp h).1,nb_symm hb h⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨(mem_nb.mp h).1,a,inA (mem_nb.mp ha).1 h,?_⟩))
    exact nb_symm hb (nb_mono hA _ ha)
  · refine Or.inr (Or.inr (Or.inr ⟨(mem_nb.mp h).1,a',inA (mem_nb.mp ha').1 h,a,?_,?_⟩))
    · exact nb_symm (mem_nb.mp ha).1 ha'
    · exact nb_symm hb (nb_mono hA _ ha)

theorem linked_card (hAB : Disjoint A B) (h3 : ∀ i ∈ A ∪ B, (nb δ p (A ∪ B) i).card ≤ 3)
    (hA1 : ∀ i ∈ A, (nb δ p A i).card ≤ 1) {b : ι} (hb : b ∈ B) :
    (B.filter (Linked δ p (A ∪ B) A b)).card ≤ 10 := by
  let T : ι → Finset ι := fun a => if a ∈ A then
    (nb δ p B a).erase b ∪ (nb δ p A a).biUnion fun a' => nb δ p B a' else {a}
  have hbY : b ∈ A ∪ B := mem_union_right _ hb
  have hsub : B.filter (Linked δ p (A ∪ B) A b) ⊆ insert b ((nb δ p (A ∪ B) b).biUnion T) := by
    intro c hc
    obtain ⟨hcB,h⟩ := mem_filter.mp hc
    have hcA : c ∉ A := disjoint_right.mp hAB hcB
    rw [mem_insert, mem_biUnion]
    by_cases hbc : c = b
    · exact Or.inl hbc
    right
    rcases h with h | ⟨_,h⟩ | ⟨_,a,ha,h⟩ | ⟨_,a,ha,a',ha',h⟩
    · exact absurd h.symm hbc
    · exact ⟨c,h,by simp [T, hcA]⟩
    · refine ⟨a,nb_mono subset_union_left _ ha,?_⟩
      simp only [T, if_pos (mem_nb.mp ha).1]
      exact mem_union_left _ (mem_erase.mpr ⟨hbc,mem_nb.mpr ⟨hcB,(mem_nb.mp h).2⟩⟩)
    · refine ⟨a,nb_mono subset_union_left _ ha,?_⟩
      simp only [T, if_pos (mem_nb.mp ha).1]
      exact mem_union_right _ (mem_biUnion.mpr ⟨a',ha',mem_nb.mpr ⟨hcB,(mem_nb.mp h).2⟩⟩)
  have hT : ∀ a ∈ nb δ p (A ∪ B) b, (T a).card ≤ 3 := by
    intro a ha
    by_cases haA : a ∈ A
    · simp only [T, if_pos haA]
      have hba : b ∈ nb δ p B a := by
        have := mem_nb.mp (nb_symm hbY ha)
        exact mem_nb.mpr ⟨hb,this.2⟩
      have h4 := h3 a (mem_union_left _ haA)
      rw [nb_union hAB] at h4
      have h5 := hA1 a haA
      have h6 : ((nb δ p A a).biUnion fun a' => nb δ p B a').card ≤ (nb δ p A a).card * 2 := by
        refine card_biUnion_le_card_mul _ _ _ fun a' ha' => ?_
        have h7 := h3 a' (mem_union_left _ (mem_nb.mp ha').1)
        rw [nb_union hAB] at h7
        have h8 := card_pos.mpr ⟨a,nb_symm haA ha'⟩
        omega
      have h9 := card_union_le ((nb δ p B a).erase b) ((nb δ p A a).biUnion fun a' => nb δ p B a')
      rw [card_erase_of_mem hba] at h9
      have := card_pos.mpr ⟨b,hba⟩
      omega
    · simp [T, haA]
  have h4 := card_le_card hsub
  have h5 := card_insert_le b ((nb δ p (A ∪ B) b).biUnion T)
  have h6 := card_biUnion_le_card_mul _ _ _ hT
  have h7 := h3 b hbY
  omega

section weak
variable (h0 : 0 < δ) (hp : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j))
  (hn : 2 < Fintype.card ι) (hnδ : Fintype.card ι * δ < 1)
include h0 hp hn hnδ

/-- One part of the split and some points with no links between them form a weak set. -/
theorem weak_split (hAB : Disjoint A B) (h3 : ∀ i ∈ A ∪ B, (nb δ p (A ∪ B) i).card ≤ 3)
    (hA1 : ∀ i ∈ A, (nb δ p A i).card ≤ 1) {B' : Finset ι} (hB : B' ⊆ B)
    (hl : ∀ i ∈ B', ∀ j ∈ B', Linked δ p (A ∪ B) A i j → i = j) (hc : d + 12 ≤ A.card + B'.card) :
    Weak δ p (A ∪ B') := by
  have hdis : Disjoint A B' := disjoint_of_subset_right hB hAB
  have hAY : A ⊆ A ∪ B := subset_union_left
  have hsubY : A ∪ B' ⊆ A ∪ B := union_subset_union_right hB
  refine weak_of_closed h0 hp hn hnδ (by rw [card_union_of_disjoint hdis]; exact hc) ?_
  let S : ι → Finset ι := fun b => insert b (nb δ p A b ∪ (nb δ p A b).biUnion fun a => nb δ p A a)
  have hS : ∀ b ∈ B', (S b).card ≤ 10 ∧ ∀ y ∈ S b, ∀ z ∈ nb δ p (A ∪ B') y, z ∈ S b := by
    intro b hb
    have hbY : b ∈ A ∪ B := mem_union_right _ (hB hb)
    constructor
    · have h4 := card_insert_le b (nb δ p A b ∪ (nb δ p A b).biUnion fun a => nb δ p A a)
      have h5 := card_union_le (nb δ p A b) ((nb δ p A b).biUnion fun a => nb δ p A a)
      have h6 := card_biUnion_le_card_mul (nb δ p A b) (fun a => nb δ p A a) 1
        fun a ha => hA1 a (mem_nb.mp ha).1
      have h7 := (card_le_card (nb_mono (δ := δ) (p := p) hAY b)).trans (h3 b hbY)
      exact h4.trans (by omega)
    · intro y hy z hz
      have hzY := nb_mono hsubY _ hz
      obtain ⟨hz1,hz2⟩ := mem_nb.mp hz
      have hzA : z ∈ A → z ∈ nb δ p A y := fun h => mem_nb.mpr ⟨h,hz2⟩
      have hzB : z ∈ B' → Linked δ p (A ∪ B) A b z → z ∈ S b := fun h hL => by
        rw [← hl b hb z h hL]; exact mem_insert_self _ _
      rcases mem_insert.mp hy with rfl | hy
      · rcases mem_union.mp hz1 with h | h
        · exact mem_insert_of_mem (mem_union_left _ (hzA h))
        · exact hzB h (Or.inr (Or.inl ⟨hbY,hzY⟩))
      rcases mem_union.mp hy with hy | hy
      · rcases mem_union.mp hz1 with h | h
        · exact mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr ⟨y,hy,hzA h⟩))
        · exact hzB h (Or.inr (Or.inr (Or.inl ⟨hbY,y,hy,hzY⟩)))
      · obtain ⟨a,ha,hya⟩ := mem_biUnion.mp hy
        rcases mem_union.mp hz1 with h | h
        · have h4 : a ∈ nb δ p A y := nb_symm (mem_nb.mp ha).1 hya
          have h5 := card_le_one.mp (hA1 y (mem_nb.mp hya).1) _ (hzA h) _ h4
          rw [h5]; exact mem_insert_of_mem (mem_union_left _ ha)
        · exact hzB h (Or.inr (Or.inr (Or.inr ⟨hbY,a,ha,y,hya,hzY⟩)))
  intro x hx
  by_cases hxS : ∃ b ∈ B', x ∈ S b
  · obtain ⟨b,hb,hxb⟩ := hxS
    exact ⟨S b,hxb,hS b hb⟩
  have hxA : x ∈ A := by
    rcases mem_union.mp hx with h | h
    · exact h
    · exact absurd ⟨x,h,mem_insert_self _ _⟩ hxS
  refine ⟨insert x (nb δ p A x),mem_insert_self _ _,?_,?_⟩
  · have := card_insert_le x (nb δ p A x)
    have := hA1 x hxA
    omega
  · intro y hy z hz
    obtain ⟨hz1,hz2⟩ := mem_nb.mp hz
    rcases mem_insert.mp hy with rfl | hy
    · rcases mem_union.mp hz1 with h | h
      · exact mem_insert_of_mem (mem_nb.mpr ⟨h,hz2⟩)
      · refine absurd ⟨z,h,mem_insert_of_mem (mem_union_left _ ?_)⟩ hxS
        exact mem_nb.mpr ⟨hxA,(mem_nb.mp (nb_symm hx hz)).2⟩
    · have hyA := (mem_nb.mp hy).1
      have hxy : x ∈ nb δ p A y := nb_symm hxA hy
      rcases mem_union.mp hz1 with h | h
      · rw [card_le_one.mp (hA1 y hyA) _ (mem_nb.mpr ⟨h,hz2⟩) _ hxy]
        exact mem_insert_self _ _
      · refine absurd ⟨z,h,mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr ⟨y,?_,hxy⟩))⟩ hxS
        exact mem_nb.mpr ⟨hyA,(mem_nb.mp (nb_symm (mem_union_left _ hyA) hz)).2⟩

omit h0 hp hn hnδ in
/-- Deletion of points that miss at least four others. -/
theorem peel (M : ℕ) (hM : e2 δ p univ ≤ M) : ∀ k,
    (∃ Y : Finset ι, Fintype.card ι < Y.card + k ∧ Y.card ≤ Fintype.card ι ∧
      ∀ i ∈ Y, (nb δ p Y i).card ≤ 3) ∨
    ∃ Y : Finset ι, Y.card + k = Fintype.card ι ∧ e2 δ p Y + 8*k ≤ M := by
  intro k
  induction k with
  | zero => exact Or.inr ⟨univ,by simp,by omega⟩
  | succ k ih =>
    rcases ih with ⟨Y,h1,h2,h3⟩ | ⟨Y,h1,h2⟩
    · exact Or.inl ⟨Y,by omega,h2,h3⟩
    · by_cases h : ∀ i ∈ Y, (nb δ p Y i).card ≤ 3
      · exact Or.inl ⟨Y,by omega,by omega,h⟩
      · push Not at h
        obtain ⟨i,hi,h3⟩ := h
        have h4 := e2_erase (δ := δ) (p := p) hi
        have h5 := card_erase_add_one hi
        exact Or.inr ⟨Y.erase i,by omega,by omega⟩

/-- Among `2d+2` points with few missing pairs there is a weak set of `d+12` points. -/
theorem find_weak (hd : 200 ≤ d) (hcard : Fintype.card ι = 2*d+2) (he : e2 δ p univ ≤ 6*d+2) :
    ∃ Y, d + 12 ≤ Y.card ∧ Weak δ p Y := by
  rcases peel _ he 12 with ⟨Y,h1,h2,h3⟩ | ⟨Y,h1,h2⟩
  · obtain ⟨A,B,hAB,rfl,hle,hA1,_⟩ := split h3
    rw [card_union_of_disjoint hAB] at h1 h2
    obtain ⟨B',hB,hBc,hl⟩ := greedy (B := B) (R := Linked δ p (A ∪ B) A) (fun i => Or.inl rfl)
      (fun i j h => linked_symm subset_union_left h) (fun b hb => linked_card hAB h3 hA1 hb)
      (d + 12 - A.card) (by omega)
    refine ⟨A ∪ B',?_,weak_split h0 hp hn hnδ hAB h3 hA1 hB hl (by omega)⟩
    rw [card_union_of_disjoint (disjoint_of_subset_right hB hAB)]
    omega
  · obtain ⟨Y',_,h3,h4⟩ := trim h0 hp hn hnδ (s := d+12) (by omega) (d-22) Y (by omega) (by omega)
    exact ⟨Y',h3,h4⟩

end weak

#print axioms find_weak

end ContactProofs.PaperA.Tol
