/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FrameDefect
import ContactProofs.PaperA.StarSign

/-! # Five critical components and few outside points: one larger component -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {ι ω : Type*} [Fintype ι] [Fintype ω]

/-- The same misses, except possibly at antipodal pairs. -/
def Alike (b : ι → E d) (v : ω → E d) (A : Finset (Finset ι)) (x x' : ω) : Prop :=
  ∀ C ∈ A, C.card ≠ 2 → ∀ i ∈ C, ⟪v x,b i⟫ ≠ 1 → ⟪v x',b i⟫ ≠ 1

namespace Frame
variable {b : ι → E d} {v : ω → E d} {g : ω → ℝ} {A : Finset (Finset ι)} {y : ι → ℝ}
  (F : Frame b v g A y)
include F

omit [Fintype ω] in
theorem reversed (hd : 9 ≤ d) {x x' w : ω} (h : x ≠ x') (hw : w ≠ x) (hw' : w ≠ x')
    (hs : Alike b v A x x') :
    let T := A.filter fun C => ∃ i ∈ C, ⟪v x,b i⟫ ≠ 1 ∧ ⟪v x',b i⟫ = 1
    g x = g x' ∧ g x ^ 2 = 2 * (T.card : ℝ) ∧ 4 ≤ T.card ∧ T ⊆ A.filter fun C => C.card = 2 := by
  intro T
  obtain ⟨h1,h2,h3,h4⟩ := F.repeated h hs
  have h5 := F.big hd x
  have h6 : (2:ℝ) < T.card := by
    change g x ^ 2 = 2 * (T.card : ℝ) at h2
    nlinarith
  have h7 : 2 < T.card := by exact_mod_cast h6
  obtain ⟨k,hk⟩ := h4 w hw hw'
  change T.card = k + k at hk
  exact ⟨h1,h2,by omega,fun C hC => mem_filter.mpr ⟨(mem_filter.mp hC).1,h3 C hC⟩⟩

omit [Fintype ω] in
theorem no_three (hd : 9 ≤ d) (hA : A.card = 5) {x₁ x₂ x₃ : ω} (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃)
    (h23 : x₂ ≠ x₃) (a12 : Alike b v A x₁ x₂) (a13 : Alike b v A x₁ x₃)
    (a23 : Alike b v A x₂ x₃) : False := by
  obtain ⟨_,_,c12,_⟩ := F.reversed hd h12 h13.symm h23.symm a12
  obtain ⟨_,_,c13,_⟩ := F.reversed hd h13 h12.symm h23 a13
  obtain ⟨_,_,c23,_⟩ := F.reversed hd h23 h12 h13 a23
  have key : ∀ C ∈ A, (if ∃ i ∈ C, ⟪v x₁,b i⟫ ≠ 1 ∧ ⟪v x₂,b i⟫ = 1 then 1 else 0) +
      (if ∃ i ∈ C, ⟪v x₁,b i⟫ ≠ 1 ∧ ⟪v x₃,b i⟫ = 1 then 1 else 0) +
      (if ∃ i ∈ C, ⟪v x₂,b i⟫ ≠ 1 ∧ ⟪v x₃,b i⟫ = 1 then 1 else 0) ≤ 2 := by
    intro C hC
    by_cases h1 : ∃ i ∈ C, ⟪v x₁,b i⟫ ≠ 1 ∧ ⟪v x₂,b i⟫ = 1
    swap
    · rw [if_neg h1]; split_ifs <;> omega
    by_cases h2 : ∃ i ∈ C, ⟪v x₁,b i⟫ ≠ 1 ∧ ⟪v x₃,b i⟫ = 1
    swap
    · rw [if_neg h2]; split_ifs <;> omega
    by_cases h3 : ∃ i ∈ C, ⟪v x₂,b i⟫ ≠ 1 ∧ ⟪v x₃,b i⟫ = 1
    swap
    · rw [if_neg h3,if_pos h1,if_pos h2]
    exfalso
    obtain ⟨i,hi,m1,t2⟩ := h1
    obtain ⟨j,hj,m2,t3⟩ := h3
    obtain ⟨k,hk,m1',t3'⟩ := h2
    obtain rfl := F.uniq hC hi hk m1 m1'
    have h2 : C.card = 2 := by
      by_contra hn
      exact a12 C hC hn i hi m1 t2
    obtain ⟨p,hp,hne,he,_⟩ := F.pair hC h2 hi
    obtain ⟨q,⟨hq,hm⟩,_⟩ := F.one x₃ C hC
    have hjp : j = p := by
      rw [he,mem_insert,mem_singleton] at hj
      exact hj.resolve_left fun e => m2 (e ▸ t2)
    rw [he,mem_insert,mem_singleton] at hq
    rcases hq with e | e
    · exact hm (e ▸ t3')
    · exact hm (by rw [e,← hjp]; exact t3)
  have hs := sum_le_sum key
  simp only [sum_add_distrib,sum_const,smul_eq_mul,hA] at hs
  simp only [← card_filter] at hs
  omega

omit [Fintype ω] in
/-- Two couples which reverse all signs force a large entry of the relation. -/
theorem heavy (hd : 9 ≤ d) {C : Finset ι} (hC : C ∈ A)
    (h4 : (A.filter fun C => C.card = 2).card = 4) {x x' p p' : ω} (hx : x ≠ x') (hp : p ≠ p')
    (ax : Alike b v A x x') (ap : Alike b v A p p') {i j : ι} (hi : i ∈ C) (hj : j ∈ C)
    (hij : i ≠ j) (m1 : ⟪v x,b i⟫ ≠ 1) (m2 : ⟪v x',b i⟫ ≠ 1) (m3 : ⟪v p,b j⟫ ≠ 1)
    (m4 : ⟪v p',b j⟫ ≠ 1) : 1/3 < y i := by
  have n1 : p ≠ x := fun e => hij (F.uniq hC hi hj m1 (e ▸ m3))
  have n2 : p ≠ x' := fun e => hij (F.uniq hC hi hj m2 (e ▸ m3))
  have n3 : p' ≠ x := fun e => hij (F.uniq hC hi hj m1 (e ▸ m4))
  have n4 : p' ≠ x' := fun e => hij (F.uniq hC hi hj m2 (e ▸ m4))
  obtain ⟨g1,s1,c1,t1⟩ := F.reversed hd hx n1 n2 ax
  obtain ⟨g2,s2,c2,t2⟩ := F.reversed hd hp n1.symm n3.symm ap
  have e1 := card_le_card t1
  have e2 := card_le_card t2
  rw [h4] at e1 e2
  rw [le_antisymm e1 c1] at s1
  rw [le_antisymm e2 c2] at s2
  have hgp := F.gpos p
  have hgx := F.gpos x
  have g3 : g p = g x := by nlinarith
  have hD : ⟪v x + v x' - (v p + v p'),v x + v x' - (v p + v p')⟫ = 32 := by
    simp only [inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,F.norm,
      F.touch _ _ hx,F.touch _ _ hx.symm,F.touch _ _ hp,F.touch _ _ hp.symm,F.touch _ _ n1,
      F.touch _ _ n1.symm,F.touch _ _ n2,F.touch _ _ n2.symm,F.touch _ _ n3,F.touch _ _ n3.symm,
      F.touch _ _ n4,F.touch _ _ n4.symm,← g1,← g2,g3]
    push_cast at s1
    linarith
  have t3 : ⟪v p,b i⟫ = 1 := by
    by_contra h; exact hij (F.uniq hC hi hj h m3)
  have t4 : ⟪v p',b i⟫ = 1 := by
    by_contra h; exact hij (F.uniq hC hi hj h m4)
  have hc := real_inner_mul_inner_self_le (v x + v x' - (v p + v p')) (b i)
  rw [hD,F.unit,inner_sub_left,inner_add_left,inner_add_left,t3,t4] at hc
  have v1 := F.value hC hi m1
  have v2 := F.value hC hi m2
  have hy := F.pos C hC i hi
  have hz : y i * (⟪v x,b i⟫ + ⟪v x',b i⟫ - (1 + 1)) = -2 := by linear_combination -v1 - v2
  have h8 : 4 ≤ 32 * y i ^ 2 := by
    have := mul_le_mul_of_nonneg_left hc (sq_nonneg (y i))
    nlinarith
  nlinarith

/-- At most one component has more than two points is impossible. -/
theorem two_large (hd : 9 ≤ d) (hA : A.card = 5)
    (hm : (A.biUnion id).card + d ≤ Fintype.card ω + 14) :
    2 ≤ (A.filter fun C => C.card ≠ 2).card := by
  by_contra! hl
  have hu : (A.biUnion id).card = ∑ C ∈ A, C.card :=
    card_biUnion fun C hC D hD hne => F.disj C hC D hD hne
  have hu2 : ∑ _C ∈ A, 2 ≤ ∑ C ∈ A, C.card := sum_le_sum fun C hC => F.two C hC
  rw [sum_const,hA] at hu2
  rcases Nat.lt_or_ge (A.filter fun C => C.card ≠ 2).card 1 with h0 | h1
  · have hall : ∀ C ∈ A, C.card = 2 := by
      intro C hC
      by_contra h
      have : 0 < (A.filter fun C => C.card ≠ 2).card := card_pos.mpr ⟨C,mem_filter.mpr ⟨hC,h⟩⟩
      omega
    have hal : ∀ x x', Alike b v A x x' := fun x x' C hC h => absurd (hall C hC) h
    obtain ⟨x₁,x₂,x₃,h12,h13,h23⟩ := Fintype.two_lt_card_iff.mp
      (show 2 < Fintype.card ω by simp at hu2; omega)
    exact F.no_three hd hA h12 h13 h23 (hal _ _) (hal _ _) (hal _ _)
  obtain ⟨C,hC⟩ := card_eq_one.mp (show (A.filter fun C => C.card ≠ 2).card = 1 by omega)
  have hCA : C ∈ A ∧ C.card ≠ 2 := by
    have : C ∈ A.filter fun C => C.card ≠ 2 := by rw [hC]; exact mem_singleton_self C
    exact mem_filter.mp this
  have h4 : (A.filter fun C => C.card = 2).card = 4 := by
    have := card_filter_add_card_filter_not (s := A) (p := fun C => C.card = 2)
    change _ + (A.filter fun C => C.card ≠ 2).card = _ at this
    rw [hC,card_singleton,hA] at this
    omega
  have hsz : (A.biUnion id).card = 8 + C.card := by
    rw [hu,← sum_filter_add_sum_filter_not A (fun C => C.card = 2),
      sum_congr rfl fun D hD => (mem_filter.mp hD).2,sum_const,h4]
    change 4 • 2 + ∑ D ∈ A.filter (fun C => C.card ≠ 2),D.card = _
    rw [hC,sum_singleton]
    simp
  have hal : ∀ x x', ∀ i ∈ C, ⟪v x,b i⟫ ≠ 1 → ⟪v x',b i⟫ ≠ 1 → Alike b v A x x' := by
    intro x x' i hi h h' D hD hne j hj hm
    have : D ∈ A.filter fun C => C.card ≠ 2 := mem_filter.mpr ⟨hD,hne⟩
    rw [hC,mem_singleton] at this
    subst this
    rwa [← F.uniq hCA.1 hi hj h hm]
  have hex : ∀ x, ∃ i ∈ C, ⟪v x,b i⟫ ≠ 1 := fun x => by
    obtain ⟨i,h,_⟩ := F.one x C hCA.1
    exact ⟨i,h⟩
  choose f hf hfm using hex
  have hfib : ∀ i ∈ C, (univ.filter fun x => f x = i).card ≤ 2 := by
    intro i hi
    by_contra! h
    obtain ⟨x₁,x₂,x₃,m1,m2,m3,h12,h13,h23⟩ := two_lt_card_iff.mp h
    simp only [mem_filter,mem_univ,true_and] at m1 m2 m3
    have q1 : ⟪v x₁,b i⟫ ≠ 1 := m1 ▸ hfm x₁
    have q2 : ⟪v x₂,b i⟫ ≠ 1 := m2 ▸ hfm x₂
    have q3 : ⟪v x₃,b i⟫ ≠ 1 := m3 ▸ hfm x₃
    exact F.no_three hd hA h12 h13 h23 (hal _ _ i hi q1 q2) (hal _ _ i hi q1 q3)
      (hal _ _ i hi q2 q3)
  have hsum : Fintype.card ω = ∑ i ∈ C, (univ.filter fun x => f x = i).card := by
    rw [← card_univ]
    exact card_eq_sum_card_fiberwise fun x _ => hf x
  let S := C.filter fun i => (univ.filter fun x => f x = i).card = 2
  have hS : 3 ≤ S.card := by
    have h : ∑ i ∈ C, (univ.filter fun x => f x = i).card ≤
        ∑ i ∈ C, (1 + if (univ.filter fun x => f x = i).card = 2 then 1 else 0) := by
      refine sum_le_sum fun i hi => ?_
      have := hfib i hi
      split_ifs with h <;> omega
    rw [sum_add_distrib,← card_filter,sum_const,← hsum] at h
    change _ ≤ _ + S.card at h
    simp at h
    omega
  obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ := two_lt_card_iff.mp hS
  have hp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1/3 < y i := by
    intro i hi j hj hne
    obtain ⟨hi,h2⟩ := mem_filter.mp hi
    obtain ⟨hj,h2'⟩ := mem_filter.mp hj
    obtain ⟨x,x',hx,he⟩ := card_eq_two.mp h2
    obtain ⟨p,p',hp,he'⟩ := card_eq_two.mp h2'
    have q (z) (hz : z ∈ ({x,x'} : Finset ω)) : ⟪v z,b i⟫ ≠ 1 := by
      rw [← he] at hz
      exact (mem_filter.mp hz).2 ▸ hfm z
    have q' (z) (hz : z ∈ ({p,p'} : Finset ω)) : ⟪v z,b j⟫ ≠ 1 := by
      rw [← he'] at hz
      exact (mem_filter.mp hz).2 ▸ hfm z
    have q1 := q x (by simp)
    have q2 := q x' (by simp)
    have q3 := q' p (by simp)
    have q4 := q' p' (by simp)
    exact F.heavy hd hCA.1 h4 hx hp (hal _ _ i hi q1 q2) (hal _ _ j hj q3 q4) hi hj hne q1 q2 q3 q4
  have h1 := hp i hi j hj hij
  have h2 := hp j hj i hi hij.symm
  have h3 := hp k hk i hi hik.symm
  have h5 : ∑ l ∈ ({i,j,k} : Finset ι), y l ≤ ∑ l ∈ C, y l := by
    refine sum_le_sum_of_subset_of_nonneg ?_ fun l hl _ => (F.pos C hCA.1 l hl).le
    intro l hl
    simp only [mem_insert,mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact (mem_filter.mp hi).1
    · exact (mem_filter.mp hj).1
    · exact (mem_filter.mp hk).1
  rw [F.sum C hCA.1,sum_insert (by simp [hij,hik]),sum_pair hjk] at h5
  linarith

end Frame
#print axioms Frame.two_large
end ContactProofs.PaperA
