/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.ShortGraph

/-! # Deletions that leave a weak set -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA.Tol

variable {ι : Type*} [Fintype ι] {d : ℕ} {δ : ℝ} {p : ι → E d} {Y : Finset ι}

/-- Points of `Y` that miss `i`. -/
def nb (δ : ℝ) (p : ι → E d) (Y : Finset ι) (i : ι) : Finset ι :=
  Y.filter fun j => i ≠ j ∧ 1 + δ < dist (p i) (p j) ^ 2

/-- Twice the number of missing pairs in `Y`. -/
def e2 (δ : ℝ) (p : ι → E d) (Y : Finset ι) : ℕ := ∑ i ∈ Y, (nb δ p Y i).card

def Weak (δ : ℝ) (p : ι → E d) (Y : Finset ι) : Prop :=
  Below (far δ p) Y (1 + 2*(Fintype.card ι)^2*δ)

theorem mem_nb {i j : ι} : j ∈ nb δ p Y i ↔ j ∈ Y ∧ i ≠ j ∧ 1 + δ < dist (p i) (p j) ^ 2 := by
  simp [nb]

theorem nb_symm {i j : ι} (hi : i ∈ Y) (h : j ∈ nb δ p Y i) : i ∈ nb δ p Y j := by
  obtain ⟨h1,h2,h3⟩ := mem_nb.mp h
  exact mem_nb.mpr ⟨hi,h2.symm,by rwa [dist_comm]⟩

theorem degree_missing {i : ι} (hi : i ∈ Y) : (missing δ p Y).degree i = (nb δ p Y i).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext j
  rw [SimpleGraph.mem_neighborFinset, mem_nb]
  change (i ≠ j ∧ i ∈ Y ∧ j ∈ Y ∧ _) ↔ _
  tauto

theorem degree_missing_zero {i : ι} (hi : i ∉ Y) : (missing δ p Y).degree i = 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, card_eq_zero, eq_empty_iff_forall_notMem]
  intro j hj
  rw [SimpleGraph.mem_neighborFinset] at hj
  exact hi hj.2.1

theorem degree_le (i : ι) : (missing δ p Y).degree i ≤ (nb δ p Y i).card := by
  by_cases hi : i ∈ Y
  · rw [degree_missing hi]
  · rw [degree_missing_zero hi]; exact Nat.zero_le _

theorem nb_erase {i w : ι} : nb δ p (Y.erase w) i = (nb δ p Y i).erase w := by
  ext j
  simp only [mem_nb, mem_erase]; tauto

theorem e2_erase {w : ι} (hw : w ∈ Y) : e2 δ p (Y.erase w) + 2*(nb δ p Y w).card = e2 δ p Y := by
  have h1 : e2 δ p Y = (nb δ p Y w).card + ∑ i ∈ Y.erase w, (nb δ p Y i).card :=
    (add_sum_erase Y _ hw).symm
  have h2 : ∑ i ∈ Y.erase w, (nb δ p Y i).card =
      e2 δ p (Y.erase w) + ∑ i ∈ Y.erase w, if w ∈ nb δ p Y i then 1 else 0 := by
    unfold e2
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [nb_erase]
    by_cases h : w ∈ nb δ p Y i
    · rw [if_pos h, card_erase_add_one h]
    · rw [if_neg h, erase_eq_of_notMem h, add_zero]
  have h3 : ∑ i ∈ Y.erase w, (if w ∈ nb δ p Y i then 1 else 0) = (nb δ p Y w).card := by
    rw [← card_filter]
    congr 1
    ext i
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨⟨_,h4⟩,h5⟩
      exact nb_symm h4 h5
    · intro h4
      obtain ⟨h5,h6,_⟩ := mem_nb.mp h4
      exact ⟨⟨h6.symm,h5⟩,nb_symm hw h4⟩
  omega

section strong
variable (h0 : 0 < δ) (hp : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j))
  (hn : 2 < Fintype.card ι) (hnδ : Fintype.card ι * δ < 1)
include h0 hp hn hnδ

/-- A set that is not weak has a component with many missing pairs. -/
theorem strong_sum (h : ¬ Weak δ p Y) : ∃ K : (missing δ p Y).ConnectedComponent,
    4*Y.card ≤ (∑ i ∈ univ.filter (fun i => (missing δ p Y).connectedComponentMk i = K),
      (missing δ p Y).degree i) + 4*d + 6 := by
  obtain ⟨K,hK⟩ := strong_component h0 hp hn hnδ h
  obtain ⟨C,hC,hc⟩ := component_cover _ K
  have := hK C hC
  exact ⟨K,by omega⟩

theorem strong_edges (h : ¬ Weak δ p Y) : 4*Y.card ≤ e2 δ p Y + 4*d + 6 := by
  obtain ⟨K,hK⟩ := strong_sum h0 hp hn hnδ h
  have h1 : ∑ i ∈ univ.filter (fun i => (missing δ p Y).connectedComponentMk i = K),
      (missing δ p Y).degree i ≤ e2 δ p Y := by
    calc _ ≤ ∑ i, (missing δ p Y).degree i := sum_le_sum_of_subset (subset_univ _)
      _ = ∑ i ∈ Y, (missing δ p Y).degree i :=
        (sum_subset (subset_univ _) fun i _ hi => degree_missing_zero hi).symm
      _ = _ := sum_congr rfl fun i hi => degree_missing hi
  omega

/-- Vertices with two missing neighbours. -/
def twos (δ : ℝ) (p : ι → E d) (Y : Finset ι) : Finset ι := Y.filter fun i => (nb δ p Y i).card = 2

/-- With at most two missing neighbours everywhere, a set that is not weak has many vertices of
degree two, and deletion of one of them removes three of these. -/
theorem strong_two (h : ¬ Weak δ p Y) (h2 : ∀ i ∈ Y, (nb δ p Y i).card ≤ 2) (hY : d + 4 ≤ Y.card) :
    2*Y.card ≤ (twos δ p Y).card + 2*d + 4 ∧
    ∃ w ∈ Y, (twos δ p (Y.erase w)).card + 3 ≤ (twos δ p Y).card := by
  let G := missing δ p Y
  obtain ⟨K,hK⟩ := strong_sum h0 hp hn hnδ h
  have hc := component_card (missing δ p Y) K
  let V := univ.filter fun i => G.connectedComponentMk i = K
  replace hK : 4*Y.card ≤ (∑ i ∈ V, G.degree i) + 4*d + 6 := hK
  replace hc : 2*V.card ≤ (∑ i ∈ V, G.degree i) + 2 := hc
  have hle : ∀ i, G.degree i ≤ 2 := fun i => by
    by_cases hi : i ∈ Y
    · rw [degree_missing hi]; exact h2 i hi
    · rw [degree_missing_zero hi]; omega
  let V2 := V.filter fun i => G.degree i = 2
  let V1 := V.filter fun i => G.degree i = 1
  have hsum : ∑ i ∈ V, G.degree i = 2*V2.card + V1.card := by
    simp only [V1, V2, card_filter, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have := hle i
    interval_cases G.degree i <;> simp
  have hcard : V2.card + V1.card ≤ V.card := by
    rw [← card_union_of_disjoint]
    · exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    · rw [disjoint_left]
      intro i h3 h4
      have := (mem_filter.mp h3).2
      have := (mem_filter.mp h4).2
      omega
  have hV1 : V1.card ≤ 2 := by omega
  have hV2 : V2 ⊆ twos δ p Y := by
    intro i hi
    have h3 := (mem_filter.mp hi).2
    have hiY : i ∈ Y := by
      by_contra hx
      rw [degree_missing_zero hx] at h3
      omega
    exact mem_filter.mpr ⟨hiY,by rw [← degree_missing hiY]; exact h3⟩
  have hV2c := card_le_card hV2
  refine ⟨by omega,?_⟩
  -- a vertex of degree two whose neighbours have degree two
  have hex : ∃ w ∈ V2, ∀ j, G.Adj w j → G.degree j = 2 := by
    by_contra! hx
    choose! f hf1 hf2 using hx
    have hinj : (V2.image f).card ≤ V1.card := by
      refine card_le_card fun j hj => ?_
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hj
      have h3 := hf1 w hw
      have h4 : 0 < G.degree (f w) := (G.degree_pos_iff_exists_adj _).mpr ⟨w,h3.symm⟩
      have h5 := hle (f w)
      have h6 := hf2 w hw
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,by omega⟩
      rw [← SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h3]
      exact (mem_filter.mp (mem_filter.mp hw).1).2
    have hinj' : Set.InjOn f V2 := by
      intro a ha b hb hab
      have h3 := hf1 a ha
      have h4 := hf1 b hb
      have h5 : G.degree (f a) = 1 := by
        have h6 : 0 < G.degree (f a) := (G.degree_pos_iff_exists_adj _).mpr ⟨a,h3.symm⟩
        have := hle (f a)
        have := hf2 a ha
        omega
      obtain ⟨c,hc1,hc2⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp h5
      rw [← hab] at h4
      exact (hc2 a h3.symm).trans (hc2 b h4.symm).symm
    rw [card_image_of_injOn hinj'] at hinj
    omega
  obtain ⟨w,hw,hwn⟩ := hex
  have hw2 := hV2 hw
  obtain ⟨hwY,hwd⟩ := mem_filter.mp hw2
  refine ⟨w,hwY,?_⟩
  have hnbs : ∀ j ∈ nb δ p Y w, j ∈ twos δ p Y ∧ j ≠ w := fun j hj => by
    obtain ⟨h3,h4,h5⟩ := mem_nb.mp hj
    exact ⟨mem_filter.mpr ⟨h3,by rw [← degree_missing h3]; exact hwn j ⟨h4,hwY,h3,h5⟩⟩,h4.symm⟩
  have hsub : twos δ p (Y.erase w) ⊆ ((twos δ p Y).erase w) \ nb δ p Y w := by
    intro i hi
    obtain ⟨h3,h4⟩ := mem_filter.mp hi
    obtain ⟨h5,h6⟩ := mem_erase.mp h3
    rw [nb_erase] at h4
    have h7 := h2 i h6
    have h8 : w ∉ nb δ p Y i := fun hx => by
      rw [card_erase_of_mem hx] at h4; omega
    rw [erase_eq_of_notMem h8] at h4
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨h5,mem_filter.mpr ⟨h6,h4⟩⟩,fun hx => h8 (nb_symm hwY hx)⟩
  have h3 := card_le_card hsub
  rw [card_sdiff_of_subset fun j hj => mem_erase.mpr ⟨(hnbs j hj).2,(hnbs j hj).1⟩,
    card_erase_of_mem hw2, hwd] at h3
  have h4 : 3 ≤ (twos δ p Y).card := by
    have h5 : insert w (nb δ p Y w) ⊆ twos δ p Y := insert_subset hw2 fun j hj => (hnbs j hj).1
    have h6 := card_le_card h5
    rw [card_insert_of_notMem fun hx => (hnbs w hx).2 rfl, hwd] at h6
    exact h6
  omega

theorem trim_two {s : ℕ} (hs : d + 4 ≤ s) : ∀ (m : ℕ) (Y : Finset ι), Y.card = s + m →
    (∀ i ∈ Y, (nb δ p Y i).card ≤ 2) → (twos δ p Y).card + 2*d + 5 ≤ 3*m + 2*s →
    ∃ Y' ⊆ Y, s ≤ Y'.card ∧ Weak δ p Y' := by
  intro m
  induction m with
  | zero =>
    intro Y hY h2 hb
    by_cases hw : Weak δ p Y
    · exact ⟨Y,Subset.refl _,by omega,hw⟩
    · have := (strong_two h0 hp hn hnδ hw h2 (by omega)).1
      omega
  | succ m ih =>
    intro Y hY h2 hb
    by_cases hw : Weak δ p Y
    · exact ⟨Y,Subset.refl _,by omega,hw⟩
    · obtain ⟨_,w,hwY,h3⟩ := strong_two h0 hp hn hnδ hw h2 (by omega)
      obtain ⟨Y',h4,h5,h6⟩ := ih (Y.erase w) (by rw [card_erase_of_mem hwY]; omega) (fun i hi => by
        rw [nb_erase]; exact (card_le_card (erase_subset _ _)).trans (h2 i (mem_of_mem_erase hi)))
        (by omega)
      exact ⟨Y',h4.trans (erase_subset _ _),h5,h6⟩

/-- Few missing pairs: some large subset is weak. -/
theorem trim {s : ℕ} (hs : d + 4 ≤ s) : ∀ (m : ℕ) (Y : Finset ι), Y.card = s + m →
    e2 δ p Y + 4*d + 10 ≤ 6*m + 4*s → ∃ Y' ⊆ Y, s ≤ Y'.card ∧ Weak δ p Y' := by
  intro m
  induction m with
  | zero =>
    intro Y hY hb
    by_cases hw : Weak δ p Y
    · exact ⟨Y,Subset.refl _,by omega,hw⟩
    · have := strong_edges h0 hp hn hnδ hw
      omega
  | succ m ih =>
    intro Y hY hb
    by_cases h3 : ∃ w ∈ Y, 3 ≤ (nb δ p Y w).card
    · obtain ⟨w,hw,h3⟩ := h3
      have h4 := e2_erase (δ := δ) (p := p) hw
      obtain ⟨Y',h5,h6,h7⟩ := ih (Y.erase w) (by rw [card_erase_of_mem hw]; omega) (by omega)
      exact ⟨Y',h5.trans (erase_subset _ _),h6,h7⟩
    · push_neg at h3
      have h4 : 2 * (twos δ p Y).card ≤ e2 δ p Y := by
        unfold twos e2
        rw [card_filter, mul_sum]
        refine sum_le_sum fun i _ => ?_
        split <;> omega
      exact trim_two h0 hp hn hnδ hs (m+1) Y hY (fun i hi => by have := h3 i hi; omega) (by omega)

end strong

#print axioms trim

end ContactProofs.PaperA.Tol
