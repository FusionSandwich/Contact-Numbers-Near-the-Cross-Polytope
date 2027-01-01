/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FrameCases

/-! # Five critical components and few outside points: the contradiction -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {ι ω : Type*} [Fintype ι] [Fintype ω]

/-- Twice the number of noncontacts within a set of points of the sphere. -/
def around (b : ι → E d) (C : Finset ι) : ℕ :=
  ∑ i ∈ C, (C.filter fun j => j ≠ i ∧ ⟪b i,b j⟫ ≠ 0).card

theorem around_complete {b : ι → E d} {C : Finset ι}
    (h : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → ⟪b i,b j⟫ ≠ 0) : around b C = C.card * (C.card - 1) := by
  unfold around
  rw [sum_congr rfl (g := fun _ => C.card - 1),sum_const,smul_eq_mul]
  intro i hi
  rw [← card_erase_of_mem hi]
  congr 1
  ext j
  simp only [mem_filter,mem_erase]
  exact ⟨fun hh => ⟨hh.2.1,hh.1⟩,fun hh => ⟨hh.2,hh.1,h i hi j hh.2 hh.1.symm⟩⟩

namespace Frame
variable {b : ι → E d} {v : ω → E d} {g : ω → ℝ} {A : Finset (Finset ι)} {y : ι → ℝ}
  (F : Frame b v g A y)
include F

omit [Fintype ω] in
theorem union_card : (A.biUnion id).card = ∑ C ∈ A, C.card :=
  card_biUnion fun C hC D hD hne => F.disj C hC D hD hne

omit [Fintype ω] in
theorem hit_one {C : Finset ι} (hC : C ∈ A) {x : ω} {i j : ι} (hi : i ∈ C) (hj : j ∈ C)
    (hij : i ≠ j) : hit b v x i * hit b v x j = 0 := by
  unfold hit
  by_cases h1 : ⟪v x,b i⟫ = 1
  · rw [if_pos h1,zero_mul]
  by_cases h2 : ⟪v x,b j⟫ = 1
  · rw [if_pos h2,mul_zero]
  exact absurd (F.uniq hC hi hj h1 h2) hij

theorem joint_zero {C : Finset ι} (hC : C ∈ A) {i j : ι} (hi : i ∈ C) (hj : j ∈ C)
    (hij : i ≠ j) : joint b v g i j = 0 :=
  sum_eq_zero fun x _ => by rw [F.hit_one hC hi hj hij,mul_zero]

theorem joint_self (i : ι) : joint b v g i i = mass b v g i := by
  refine sum_congr rfl fun x _ => ?_
  unfold hit
  split_ifs <;> ring

omit F [Fintype ι] [Fintype ω] in
theorem hit_nonneg (x : ω) (i : ι) : 0 ≤ hit b v x i := by
  unfold hit; split_ifs <;> norm_num

theorem joint_nonneg (i j : ι) : 0 ≤ joint b v g i j :=
  sum_nonneg fun x _ => mul_nonneg (F.wt_pos x).le (mul_nonneg (hit_nonneg x i) (hit_nonneg x j))

theorem mass_nonneg (i : ι) : 0 ≤ mass b v g i :=
  sum_nonneg fun x _ => mul_nonneg (F.wt_pos x).le (hit_nonneg x i)

/-- A positive joint mass comes from an outside point with both misses, and conversely. -/
theorem joint_pos {i j : ι} (h : 0 < joint b v g i j) : ∃ x, ⟪v x,b i⟫ ≠ 1 ∧ ⟪v x,b j⟫ ≠ 1 := by
  by_contra! hn
  refine h.ne' (sum_eq_zero fun x _ => ?_)
  unfold hit
  by_cases hi : ⟪v x,b i⟫ = 1
  · rw [if_pos hi]; ring
  · rw [if_pos (hn x hi)]; ring

theorem joint_pos' {i j : ι} {x : ω} (h : ⟪v x,b i⟫ ≠ 1) (h' : ⟪v x,b j⟫ ≠ 1) :
    0 < joint b v g i j := by
  refine sum_pos' (fun x _ => mul_nonneg (F.wt_pos x).le
    (mul_nonneg (hit_nonneg x i) (hit_nonneg x j))) ⟨x,mem_univ x,?_⟩
  simp only [hit,if_neg h,if_neg h',mul_one]
  exact F.wt_pos x

variable {η : ι → ℝ}

/-- Without a correction of rank one every component is complete. -/
theorem complete [Nonempty ω]
    (hη : ∀ C ∈ A, ∀ D ∈ A, ∀ i ∈ C, ∀ j ∈ D, y i * y j * ⟪b i,b j⟫ =
      joint b v g i j - mass b v g i * mass b v g j / total g + η i * η j)
    {C : Finset ι} (hC : C ∈ A) (h0 : ∀ i ∈ C, η i = 0) :
    around b C = C.card * (C.card - 1) := by
  have hm : ∀ i ∈ C, 0 < mass b v g i := by
    intro i hi
    refine lt_of_le_of_ne (F.mass_nonneg i) fun h => ?_
    have := hη C hC C hC i hi i hi
    rw [F.joint_self,← h,h0 i hi,F.unit] at this
    have hp := F.pos C hC i hi
    have : 0 < y i * y i := mul_pos hp hp
    simp at *
    linarith
  refine around_complete fun i hi j hj hij h => ?_
  have := hη C hC C hC i hi j hj
  rw [h,F.joint_zero hC hi hj hij,h0 i hi] at this
  have hp : 0 < mass b v g i * mass b v g j / total g :=
    div_pos (mul_pos (hm i hi) (hm j hj)) F.total_pos
  linarith

/-- The larger components are stars whose leaves have a common sign. -/
structure Stars (b : ι → E d) (v : ω → E d) (g : ω → ℝ) (A : Finset (Finset ι)) (y : ι → ℝ)
    (η : ι → ℝ) (r : Finset ι → ι) : Prop where
  rel : ∀ C ∈ A, ∀ D ∈ A, ∀ i ∈ C, ∀ j ∈ D, y i * y j * ⟪b i,b j⟫ =
      joint b v g i j - mass b v g i * mass b v g j / total g + η i * η j
  mem : ∀ C ∈ A, r C ∈ C
  leaf : ∀ C ∈ A, 3 ≤ C.card → ∀ i ∈ C, ∀ j ∈ C, i ≠ r C → j ≠ r C → i ≠ j →
    ⟪b i,b j⟫ = 0 ∧ 0 < η i * η j

theorem stars [Nonempty ω] (h0 : ∀ C ∈ A, ∑ i ∈ C, η i = 0)
    (hη : ∀ C ∈ A, ∀ D ∈ A, ∀ i ∈ C, ∀ j ∈ D, y i * y j * ⟪b i,b j⟫ =
      joint b v g i j - mass b v g i * mass b v g j / total g + η i * η j)
    (h2 : 2 ≤ (A.filter fun C => C.card ≠ 2).card)
    (hr : ∀ C ∈ A, around b C ≤ 2 * (C.card - 1)) : ∃ r, Stars b v g A y η r := by
  have hm : ∀ C ∈ A, 3 ≤ C.card → ∀ i ∈ C, 0 < mass b v g i := by
    intro C hC h3 i hi
    refine lt_of_le_of_ne (F.mass_nonneg i) fun h => ?_
    have hj : ∀ j, joint b v g i j = 0 := by
      intro j
      have h1 := (sum_eq_zero_iff_of_nonneg fun x _ =>
        mul_nonneg (F.wt_pos x).le (hit_nonneg (b := b) (v := v) x i)).mp h.symm
      refine sum_eq_zero fun x hx => ?_
      rw [← mul_assoc,h1 x hx,zero_mul]
    have h1 := hη C hC C hC i hi i hi
    rw [hj,← h,F.unit] at h1
    have hp := F.pos C hC i hi
    have hpp : 0 < y i * y i := mul_pos hp hp
    have hne : η i ≠ 0 := fun e => by rw [e] at h1; simp at h1; linarith
    obtain ⟨D,hD,hDC⟩ := exists_mem_ne (show 1 < (A.filter fun C => C.card ≠ 2).card by omega) C
    obtain ⟨hDA,hD2⟩ := mem_filter.mp hD
    have hz : ∀ j ∈ D, η j = 0 := by
      intro j hjD
      have h4 := hη C hC D hDA i hi j hjD
      rw [hj,← h,F.orth C hC i hi j fun hh => hDC (F.same hDA hC hjD hh)] at h4
      simp only [mul_zero,zero_mul,zero_div,sub_zero,zero_add] at h4
      exact (mul_eq_zero.mp h4.symm).resolve_left hne
    have h5 := F.complete hη hDA hz
    have h6 := hr D hDA
    have h7 := F.two D hDA
    rw [h5] at h6
    have := Nat.le_of_mul_le_mul_right h6 (by omega)
    omega
  have hex : ∀ C, ∃ r, C ∈ A → r ∈ C ∧ (3 ≤ C.card → ∀ i ∈ C, ∀ j ∈ C, i ≠ r → j ≠ r → i ≠ j →
      ⟪b i,b j⟫ = 0 ∧ 0 < η i * η j) := by
    intro C
    by_cases hC : C ∈ A
    swap
    · obtain ⟨D,hD⟩ := card_pos.mp (show 0 < (A.filter fun C => C.card ≠ 2).card by omega)
      have := F.two D (mem_filter.mp hD).1
      obtain ⟨i,_⟩ := card_pos.mp (show 0 < D.card by omega)
      exact ⟨i,fun h => absurd h hC⟩
    by_cases h3 : 3 ≤ C.card
    · obtain ⟨r,hrC,hh⟩ := star (C := C) (E := fun i j => ⟪b i,b j⟫ ≠ 0) (η := η) (h0 C hC) h3
        (fun i hi j hj hij he => by
          have h4 := hη C hC C hC i hi j hj
          rw [not_not.mp he,F.joint_zero hC hi hj hij] at h4
          have : 0 < mass b v g i * mass b v g j / total g :=
            div_pos (mul_pos (hm C hC h3 i hi) (hm C hC h3 j hj)) F.total_pos
          linarith) (by have := hr C hC; unfold around at this; convert this)
      exact ⟨r,fun _ => ⟨hrC,fun _ i hi j hj h1 h2 h3 =>
        ⟨not_not.mp (hh i hi j hj h1 h2 h3).1,(hh i hi j hj h1 h2 h3).2⟩⟩⟩
    · have := F.two C hC
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < C.card by omega)
      exact ⟨i,fun _ => ⟨hi,fun h => absurd h h3⟩⟩
  choose r hr using hex
  exact ⟨r,hη,fun C hC => (hr C hC).1,fun C hC => (hr C hC).2⟩

variable {r : Finset ι → ι}

omit F [Fintype ι] in
/-- Another leaf. -/
theorem other_leaf {C : Finset ι} (h3 : 3 ≤ C.card) (r i : ι) : ∃ j ∈ C, j ≠ r ∧ j ≠ i := by
  have h : ({r,i} : Finset ι).card < C.card := lt_of_le_of_lt (card_le_two) (by omega)
  obtain ⟨j,hj,hn⟩ := exists_mem_notMem_of_card_lt_card h
  simp only [mem_insert,mem_singleton,not_or] at hn
  exact ⟨j,hj,hn⟩

/-- Leaves of equal sign in different stars are never missed together. -/
theorem same_sign [Nonempty ω] (S : Stars b v g A y η r) {C D : Finset ι} (hC : C ∈ A)
    (hD : D ∈ A) (hne : C ≠ D) (h3 : 3 ≤ C.card) (h3' : 3 ≤ D.card) {i j : ι} (hi : i ∈ C)
    (hj : j ∈ D) (hir : i ≠ r C) (hjr : j ≠ r D) (hs : 0 < η i * η j) (x : ω) :
    ⟪v x,b i⟫ = 1 ∨ ⟪v x,b j⟫ = 1 := by
  by_contra! hn
  have hp := F.joint_pos' (g := g) hn.1 hn.2
  obtain ⟨i',hi',h1,h2⟩ := other_leaf h3 (r C) i
  obtain ⟨j',hj',h4,h5⟩ := other_leaf h3' (r D) j
  obtain ⟨o1,s1⟩ := S.leaf C hC h3 i hi i' hi' hir h1 h2.symm
  obtain ⟨o2,s2⟩ := S.leaf D hD h3' j hj j' hj' hjr h4 h5.symm
  have e1 := S.rel C hC C hC i hi i' hi'
  have e2 := S.rel D hD D hD j hj j' hj'
  have e3 := S.rel C hC D hD i hi j hj
  have e4 := S.rel C hC D hD i' hi' j' hj'
  have ho : ∀ i ∈ C, ∀ j ∈ D, ⟪b i,b j⟫ = 0 := fun i hi j hj =>
    F.orth C hC i hi j fun hh => hne (F.same hC hD hh hj)
  rw [o1,F.joint_zero hC hi hi' h2.symm] at e1
  rw [o2,F.joint_zero hD hj hj' h5.symm] at e2
  rw [ho i hi j hj] at e3
  rw [ho i' hi' j' hj'] at e4
  have hq := F.joint_nonneg i' j'
  have hs' : 0 < η i' * η j' := by
    have : 0 < (η i * η j) * (η i' * η j') := by nlinarith [mul_pos s1 s2]
    exact (pos_iff_pos_of_mul_pos this).mp hs
  have hW := F.total_pos
  set W := total g
  have k1 : η i * η j < mass b v g i * mass b v g j / W := by linarith
  have k2 : η i' * η j' ≤ mass b v g i' * mass b v g j' / W := by linarith
  have k3 : (η i * η j) * (η i' * η j') <
      (mass b v g i * mass b v g j / W) * (mass b v g i' * mass b v g j' / W) :=
    mul_lt_mul k1 k2 hs' (hs.le.trans k1.le)
  have k4 : (η i * η j) * (η i' * η j') =
      (mass b v g i * mass b v g i' / W) * (mass b v g j * mass b v g j' / W) := by
    have a1 : η i * η i' = mass b v g i * mass b v g i' / W := by linarith
    have a2 : η j * η j' = mass b v g j * mass b v g j' / W := by linarith
    rw [← a1,← a2]; ring
  rw [k4] at k3
  exact absurd k3 (not_lt.mpr (le_of_eq (by ring)))

theorem opposite_sign [Nonempty ω] (S : Stars b v g A y η r) {C D : Finset ι} (hC : C ∈ A)
    (hD : D ∈ A) (hne : C ≠ D) {i j : ι} (hi : i ∈ C) (hj : j ∈ D) (hs : η i * η j < 0) :
    ∃ x, ⟪v x,b i⟫ ≠ 1 ∧ ⟪v x,b j⟫ ≠ 1 := by
  refine F.joint_pos (g := g) ?_
  have e := S.rel C hC D hD i hi j hj
  rw [F.orth C hC i hi j fun hh => hne (F.same hC hD hh hj)] at e
  have : 0 ≤ mass b v g i * mass b v g j / total g :=
    div_nonneg (mul_nonneg (F.mass_nonneg i) (F.mass_nonneg j)) F.total_pos.le
  linarith

/-- The product at a missed leaf is less than minus one. -/
theorem leaf_value (S : Stars b v g A y η r) {C : Finset ι} (hC : C ∈ A) (h3 : 3 ≤ C.card)
    {i : ι} (hi : i ∈ C) (hir : i ≠ r C) {x : ω} (hm : ⟪v x,b i⟫ ≠ 1) : ⟪v x,b i⟫ < -1 := by
  have hz := congrArg (fun u => ⟪b i,u⟫) (F.zero C hC)
  simp only [inner_sum,real_inner_smul_right,inner_zero_right] at hz
  have hrC := S.mem C hC
  rw [← add_sum_erase C _ hrC,← add_sum_erase (C.erase (r C)) _ (mem_erase.mpr ⟨hir,hi⟩),F.unit,
    sum_eq_zero fun j hj => by
      have h1 := mem_erase.mp hj
      have h2 := mem_erase.mp h1.2
      rw [(S.leaf C hC h3 i hi j h2.2 hir h2.1 h1.1.symm).1,mul_zero]] at hz
  have hcs : -1 ≤ ⟪b i,b (r C)⟫ := by
    have hs : 0 ≤ ⟪b i + b (r C),b i + b (r C)⟫ := real_inner_self_nonneg
    rw [inner_add_left,inner_add_right,inner_add_right,F.unit,F.unit,
      real_inner_comm (b i) (b (r C))] at hs
    linarith
  have hpr := F.pos C hC _ hrC
  have hpi := F.pos C hC i hi
  obtain ⟨k,hk,hkr,hki⟩ := other_leaf h3 (r C) i
  have hpk := F.pos C hC k hk
  have h5 : ∑ l ∈ ({r C,i,k} : Finset ι), y l ≤ ∑ l ∈ C, y l := by
    refine sum_le_sum_of_subset_of_nonneg ?_ fun l hl _ => (F.pos C hC l hl).le
    intro l hl
    simp only [mem_insert,mem_singleton] at hl
    rcases hl with rfl | rfl | rfl <;> assumption
  rw [F.sum C hC,sum_insert (by simp [hir.symm,hkr.symm]),sum_pair hki.symm] at h5
  have hv := F.value hC hi hm
  have h6 : y i ≤ y (r C) := by nlinarith
  by_contra! hh
  nlinarith

omit [Fintype ω] in
theorem le_one (x : ω) (i : ι) : ⟪v x,b i⟫ ≤ 1 := by
  by_cases h : ⟪v x,b i⟫ = 1
  · exact h.le
  · have : ∃ C ∈ A, i ∈ C := by
      by_contra! hn
      exact h (F.rest x i hn)
    obtain ⟨C,hC,hi⟩ := this
    have h1 := F.value hC hi h
    have h2 := F.pos C hC i hi
    by_contra! hh
    nlinarith

/-- Two stars with opposite signs are impossible. -/
theorem no_opposite [Nonempty ω] (hd : d = 9) (S : Stars b v g A y η r)
    (ho : ∀ i j, i ≠ j → (∀ C ∈ A, i ∉ C) → (∀ C ∈ A, j ∉ C) → ⟪b i,b j⟫ = 0)
    {C D : Finset ι} (hC : C ∈ A) (hD : D ∈ A) (hne : C ≠ D) (h3 : 3 ≤ C.card)
    (h3' : 3 ≤ D.card) {i j : ι} (hi : i ∈ C) (hj : j ∈ D) (hir : i ≠ r C) (hjr : j ≠ r D) :
    0 ≤ η i * η j := by
  by_contra! hs
  obtain ⟨i',hi',h1,h2⟩ := other_leaf h3 (r C) i
  obtain ⟨j',hj',h4,h5⟩ := other_leaf h3' (r D) j
  obtain ⟨_,s1⟩ := S.leaf C hC h3 i hi i' hi' hir h1 h2.symm
  obtain ⟨_,s2⟩ := S.leaf D hD h3' j hj j' hj' hjr h4 h5.symm
  have hs' : η i' * η j' < 0 := by
    have : 0 < (η i * η j) * (η i' * η j') := by nlinarith [mul_pos s1 s2]
    exact (neg_iff_neg_of_mul_pos this).mp hs
  obtain ⟨x,m1,m2⟩ := F.opposite_sign S hC hD hne hi hj hs
  obtain ⟨x',m3,m4⟩ := F.opposite_sign S hC hD hne hi' hj' hs'
  have hxx : x ≠ x' := fun e => h2 (F.uniq hC hi' hi m3 (e ▸ m1))
  have hO : Omits b A r := by
    refine ⟨S.mem,fun p q hpq hp hq => ?_⟩
    by_cases e1 : ∃ C ∈ A, p ∈ C
    · obtain ⟨C,hC,hpC⟩ := e1
      by_cases e3 : q ∈ C
      · have h3 : 3 ≤ C.card := by
          have : ({r C,p,q} : Finset ι).card ≤ C.card := card_le_card (by
            intro k hk
            simp only [mem_insert,mem_singleton] at hk
            rcases hk with rfl | rfl | rfl
            · exact S.mem C hC
            · exact hpC
            · exact e3)
          rwa [card_insert_of_notMem (by
            simp only [mem_insert,mem_singleton,not_or]
            exact ⟨(hp C hC).symm,(hq C hC).symm⟩),card_pair hpq] at this
        exact (S.leaf C hC h3 p hpC q e3 (hp C hC) (hq C hC) hpq).1
      · exact F.orth C hC p hpC q e3
    · push Not at e1
      by_cases e3 : ∃ C ∈ A, q ∈ C
      · obtain ⟨C,hC,hqC⟩ := e3
        rw [real_inner_comm]
        exact F.orth C hC q hqC p (e1 C hC)
      · push Not at e3
        exact ho p q hpq e1 e3
  have hex := F.expand hO (v x) (v x')
  rw [F.touch x x' hxx] at hex
  set K := univ.filter fun i => ∀ C ∈ A, i ≠ r C with hK
  have hcK : K.card = 9 := by rw [hK,F.kept hO,hd]
  have hkeep : ∀ {C}, C ∈ A → ∀ {i}, i ∈ C → i ≠ r C → i ∈ K := by
    intro C hC i hi hir
    refine mem_filter.mpr ⟨mem_univ _,fun D hD e => hir ?_⟩
    have : C = D := F.same hC hD hi (e ▸ S.mem D hD)
    rw [this]; exact e
  have hd1 : ∀ i ∈ C, ∀ j ∈ D, i ≠ j := fun i hi j hj e =>
    hne (F.same hC hD hi (e ▸ hj))
  let Q : Finset ι := {i,i',j,j'}
  have hQ : Q.card = 4 := by
    simp only [Q]
    rw [card_insert_of_notMem (by
        simp only [mem_insert,mem_singleton,not_or]
        exact ⟨h2.symm,hd1 _ hi _ hj,hd1 _ hi _ hj'⟩),
      card_insert_of_notMem (by
        simp only [mem_insert,mem_singleton,not_or]
        exact ⟨hd1 _ hi' _ hj,hd1 _ hi' _ hj'⟩),card_pair h5.symm]
  have hQK : Q ⊆ K := by
    intro k hk
    simp only [Q,mem_insert,mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact hkeep hC hi hir
    · exact hkeep hC hi' h1
    · exact hkeep hD hj hjr
    · exact hkeep hD hj' h4
  have touch_i' : ∀ {C}, C ∈ A → ∀ {p q}, p ∈ C → q ∈ C → p ≠ q → ∀ {x}, ⟪v x,b p⟫ ≠ 1 →
      ⟪v x,b q⟫ = 1 := by
    intro C hC p q hp hq hpq x hx
    by_contra h
    exact hpq (F.uniq hC hp hq hx h)
  have hterm : ∀ k ∈ K, ⟪v x,b k⟫ * ⟪v x',b k⟫ ≤ 1 - if k ∈ Q then 2 else 0 := by
    intro k hk
    have hkr := (mem_filter.mp hk).2
    split_ifs with hq
    · simp only [Q,mem_insert,mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · rw [touch_i' hC hi' hi h2 m3]; linarith [F.leaf_value S hC h3 hi hir m1]
      · rw [touch_i' hC hi hi' h2.symm m1]; linarith [F.leaf_value S hC h3 hi' h1 m3]
      · rw [touch_i' hD hj' hj h5 m4]; linarith [F.leaf_value S hD h3' hj hjr m2]
      · rw [touch_i' hD hj hj' h5.symm m2]; linarith [F.leaf_value S hD h3' hj' h4 m4]
    · rw [sub_zero]
      by_cases hB : ∃ B ∈ A, k ∈ B
      swap
      · push Not at hB
        rw [F.rest x k hB,F.rest x' k hB]; norm_num
      obtain ⟨B,hB,hkB⟩ := hB
      by_cases hB2 : B.card = 2
      · rcases F.sign hB hB2 hkB x with e | e <;> rcases F.sign hB hB2 hkB x' with e' | e' <;>
          rw [e,e'] <;> norm_num
      have hB3 : 3 ≤ B.card := by have := F.two B hB; omega
      have hx1 : ⟪v x,b k⟫ = 1 := by
        by_cases hBC : B = C
        · subst hBC
          exact touch_i' hC hi hkB (fun e => hq (by simp [Q,e])) m1
        by_cases hBD : B = D
        · subst hBD
          exact touch_i' hD hj hkB (fun e => hq (by simp [Q,e])) m2
        obtain ⟨k',hk',e1,e2⟩ := other_leaf hB3 (r B) k
        have hk0 : η k ≠ 0 := fun e => by
          have := (S.leaf B hB hB3 k hkB k' hk' (hkr B hB) e1 e2.symm).2
          rw [e,zero_mul] at this
          exact lt_irrefl _ this
        have hor : 0 < η i * η k ∨ 0 < η j * η k := by
          rcases lt_or_gt_of_ne hk0 with e | e
          · rcases mul_neg_iff.mp hs with ⟨_,q⟩ | ⟨q,_⟩
            · exact Or.inr (mul_pos_of_neg_of_neg q e)
            · exact Or.inl (mul_pos_of_neg_of_neg q e)
          · rcases mul_neg_iff.mp hs with ⟨q,_⟩ | ⟨_,q⟩
            · exact Or.inl (mul_pos q e)
            · exact Or.inr (mul_pos q e)
        rcases hor with e | e
        · exact (F.same_sign S hC hB (Ne.symm hBC) h3 hB3 hi hkB hir (hkr B hB) e x).resolve_left m1
        · exact (F.same_sign S hD hB (Ne.symm hBD) h3' hB3 hj hkB hjr (hkr B hB) e x).resolve_left m2
      rw [hx1,one_mul]
      exact F.le_one x' k
  have hsum := sum_le_sum hterm
  rw [← hex,sum_sub_distrib,sum_const,hcK,← sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr hQK,sum_const,hQ] at hsum
  have := F.big (by omega) x
  have := F.big (by omega) x'
  norm_num at hsum
  linarith

/-- The contradiction for `d-1` outside points in dimensions nine and ten. -/
theorem absurd_five {t : ℕ} (hd : 9 ≤ d) (hA : A.card = 5) (hu : (A.biUnion id).card ≤ 13)
    (hm : (A.biUnion id).card + d + t ≤ Fintype.card ω + 14)
    (hp : ∀ C ∈ A, ∀ D ∈ A, C ≠ D → around b C + around b D ≤ 2*(C.card-1) + 2*(D.card-1) + 2*t)
    (h1 : t = 0 → ∀ C ∈ A, around b C ≤ 2 * (C.card - 1))
    (h0 : t = 0 → ∀ i j, i ≠ j → (∀ C ∈ A, i ∉ C) → (∀ C ∈ A, j ∉ C) → ⟪b i,b j⟫ = 0) :
    False := by
  have h2 := F.two_large hd hA (by omega)
  have hu1 : (A.biUnion id).card = ∑ C ∈ A, C.card :=
    card_biUnion fun C hC D hD hne => F.disj C hC D hD hne
  have hu2 : ∑ _C ∈ A, 2 ≤ ∑ C ∈ A, C.card := sum_le_sum fun C hC => F.two C hC
  rw [sum_const,hA] at hu2
  have : Nonempty ω := Fintype.card_pos_iff.mp (by simp at hu2; omega)
  have hdim := F.dims.1
  obtain ⟨η,e0,e1,e2⟩ := F.rank_one (by omega)
  have hlarge : ∀ C ∈ A.filter fun C => C.card ≠ 2, C ∈ A ∧ 3 ≤ C.card := by
    intro C hC
    obtain ⟨hC,h⟩ := mem_filter.mp hC
    have := F.two C hC
    exact ⟨hC,by omega⟩
  by_cases hlt : (A.biUnion id).card < Fintype.card ω + A.card
  · obtain ⟨C,hC,D,hD,hne⟩ := one_lt_card.mp (show 1 < (A.filter fun C => C.card ≠ 2).card by omega)
    obtain ⟨hC,c3⟩ := hlarge C hC
    obtain ⟨hD,d3⟩ := hlarge D hD
    have h5 := hp C hC D hD hne
    rw [F.complete e1 hC fun i _ => e2 hlt i,F.complete e1 hD fun i _ => e2 hlt i] at h5
    have := Nat.mul_le_mul_right (C.card-1) c3
    have := Nat.mul_le_mul_right (D.card-1) d3
    omega
  have ht : t = 0 := by omega
  have hd9 : d = 9 := by omega
  obtain ⟨r,S⟩ := F.stars e0 e1 h2 (h1 ht)
  let L := (A.filter fun C => C.card ≠ 2).biUnion fun C => C.erase (r C)
  have memL : ∀ k, k ∈ L ↔ ∃ C ∈ A, 3 ≤ C.card ∧ k ∈ C ∧ k ≠ r C := by
    intro k
    simp only [L,mem_biUnion,mem_erase]
    exact ⟨fun ⟨C,hC,h,h'⟩ => ⟨C,(hlarge C hC).1,(hlarge C hC).2,h',h⟩,
      fun ⟨C,hC,h,h',h''⟩ => ⟨C,mem_filter.mpr ⟨hC,by omega⟩,h'',h'⟩⟩
  have honce : ∀ x, ∀ k ∈ L, ∀ l ∈ L, ⟪v x,b k⟫ ≠ 1 → ⟪v x,b l⟫ ≠ 1 → k = l := by
    intro x k hk l hl m m'
    obtain ⟨C,hC,h3,hkC,hkr⟩ := (memL k).mp hk
    obtain ⟨D,hD,h3',hlD,hlr⟩ := (memL l).mp hl
    by_cases hCD : C = D
    · subst hCD; exact F.uniq hC hkC hlD m m'
    have hge := F.no_opposite hd9 S (h0 ht) hC hD hCD h3 h3' hkC hlD hkr hlr
    have hn1 : ∀ {C}, C ∈ A → 3 ≤ C.card → ∀ {k}, k ∈ C → k ≠ r C → η k ≠ 0 := by
      intro C hC h3 k hk hkr e
      obtain ⟨k',hk',q1,q2⟩ := other_leaf h3 (r C) k
      have := (S.leaf C hC h3 k hk k' hk' hkr q1 q2.symm).2
      rw [e,zero_mul] at this
      exact lt_irrefl _ this
    have hpos : 0 < η k * η l := lt_of_le_of_ne hge
      (mul_ne_zero (hn1 hC h3 hkC hkr) (hn1 hD h3' hlD hlr)).symm
    rcases F.same_sign S hC hD hCD h3 h3' hkC hlD hkr hlr hpos x with e | e
    · exact absurd e m
    · exact absurd e m'
  let φ : ω → Option ι := fun x => if h : ∃ k ∈ L, ⟪v x,b k⟫ ≠ 1 then some h.choose else none
  have hφ1 : ∀ x k, k ∈ L → ⟪v x,b k⟫ ≠ 1 → φ x = some k := by
    intro x k hk hm
    have h : ∃ k ∈ L, ⟪v x,b k⟫ ≠ 1 := ⟨k,hk,hm⟩
    simp only [φ,dif_pos h]
    exact congrArg some (honce x _ h.choose_spec.1 k hk h.choose_spec.2 hm)
  have hφ2 : ∀ x k, φ x = some k → k ∈ L ∧ ⟪v x,b k⟫ ≠ 1 := by
    intro x k hk
    simp only [φ] at hk
    split_ifs at hk with h
    rw [← Option.some.inj hk]
    exact h.choose_spec
  have hinj : Function.Injective φ := by
    intro x x' he
    by_contra hne
    have hal : Alike b v A x x' := by
      intro C hC hn i hi hm
      have h3 : 3 ≤ C.card := by have := F.two C hC; omega
      by_cases hir : i = r C
      · obtain ⟨j,⟨hj,hmj⟩,_⟩ := F.one x' C hC
        by_cases hjr : j = r C
        · rwa [hir,← hjr]
        · exfalso
          have h4 := hφ1 x' j ((memL j).mpr ⟨C,hC,h3,hj,hjr⟩) hmj
          rw [← he] at h4
          exact hjr (hir ▸ F.uniq hC hj hi (hφ2 x j h4).2 hm)
      · have h4 := hφ1 x i ((memL i).mpr ⟨C,hC,h3,hi,hir⟩) hm
        rw [he] at h4
        exact (hφ2 x' i h4).2
    have : ∃ w, w ≠ x ∧ w ≠ x' := by
      have h : ({x,x'} : Finset ω).card < (univ : Finset ω).card :=
        lt_of_le_of_lt card_le_two (by rw [card_univ]; simp at hu2; omega)
      obtain ⟨w,_,hw⟩ := exists_mem_notMem_of_card_lt_card h
      simp only [mem_insert,mem_singleton,not_or] at hw
      exact ⟨w,hw⟩
    obtain ⟨w,hw,hw'⟩ := this
    obtain ⟨_,_,h4,h5⟩ := F.reversed hd hne hw hw' hal
    have h6 := card_le_card h5
    have h7 := card_filter_add_card_filter_not (s := A) (p := fun C => C.card = 2)
    change _ + (A.filter fun C => C.card ≠ 2).card = _ at h7
    omega
  have hle : Fintype.card ω ≤ L.card + 1 := by
    have h : univ.image φ ⊆ insertNone L := by
      intro o ho
      obtain ⟨x,_,rfl⟩ := mem_image.mp ho
      rw [mem_insertNone]
      exact fun k hk => (hφ2 x k hk).1
    have := card_le_card h
    rwa [card_image_of_injective _ hinj,card_univ,card_insertNone] at this
  have hL : L.card + (A.filter fun C => C.card ≠ 2).card =
      ∑ C ∈ A.filter (fun C => C.card ≠ 2), C.card := by
    simp only [L]
    rw [card_biUnion fun C hC D hD hne => disjoint_left.mpr fun k hk hk' =>
      disjoint_left.mp (F.disj C (hlarge C hC).1 D (hlarge D hD).1 hne) (mem_of_mem_erase hk)
        (mem_of_mem_erase hk'),card_eq_sum_ones,← sum_add_distrib]
    refine sum_congr rfl fun C hC => ?_
    obtain ⟨hC,h3⟩ := hlarge C hC
    rw [card_erase_of_mem (S.mem C hC)]
    omega
  have h8 := sum_filter_add_sum_filter_not A (fun C => C.card = 2) fun C => C.card
  rw [sum_congr rfl fun D hD => (mem_filter.mp hD).2,sum_const,smul_eq_mul] at h8
  change _ + ∑ C ∈ A.filter (fun C => C.card ≠ 2), C.card = _ at h8
  have h7 := card_filter_add_card_filter_not (s := A) (p := fun C => C.card = 2)
  change _ + (A.filter fun C => C.card ≠ 2).card = _ at h7
  have h9 : ∑ _C ∈ A.filter (fun C => C.card ≠ 2), 3 ≤ ∑ C ∈ A.filter (fun C => C.card ≠ 2), C.card :=
    sum_le_sum fun C hC => (hlarge C hC).2
  rw [sum_const,smul_eq_mul] at h9
  omega

end Frame
#print axioms Frame.absurd_five
end ContactProofs.PaperA
