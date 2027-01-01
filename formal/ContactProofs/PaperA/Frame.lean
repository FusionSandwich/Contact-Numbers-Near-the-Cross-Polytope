/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Outside

/-! # Critical spheres with few outside points

`b` lists the unit vectors of the points on a critical sphere and `A` its critical components
with their positive relations `y`. The vectors `v` belong to mutually touching outside points
which miss exactly one point of every component and touch all other points of the sphere. -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {ι ω : Type*} [Fintype ι]

structure Frame (b : ι → E d) (v : ω → E d) (g : ω → ℝ) (A : Finset (Finset ι))
    (y : ι → ℝ) : Prop where
  unit : ∀ i, ⟪b i,b i⟫ = 1
  neg : ∀ i j, i ≠ j → ⟪b i,b j⟫ ≤ 0
  disj : ∀ C ∈ A, ∀ D ∈ A, C ≠ D → Disjoint C D
  two : ∀ C ∈ A, 2 ≤ C.card
  orth : ∀ C ∈ A, ∀ i ∈ C, ∀ j, j ∉ C → ⟪b i,b j⟫ = 0
  pos : ∀ C ∈ A, ∀ i ∈ C, 0 < y i
  sum : ∀ C ∈ A, ∑ i ∈ C, y i = 1
  zero : ∀ C ∈ A, ∑ i ∈ C, y i • b i = 0
  one : ∀ x, ∀ C ∈ A, ∃! i, i ∈ C ∧ ⟪v x,b i⟫ ≠ 1
  rest : ∀ x i, (∀ C ∈ A, i ∉ C) → ⟪v x,b i⟫ = 1
  gpos : ∀ x, 0 < g x
  norm : ∀ x, ⟪v x,v x⟫ = g x ^2 + 2*g x
  touch : ∀ x x', x ≠ x' → ⟪v x,v x'⟫ = g x + g x'
  size : Fintype.card ι = d + A.card
  det : ∀ u : E d, (∀ i, ⟪u,b i⟫ = 0) → u = 0

namespace Frame
variable {b : ι → E d} {v : ω → E d} {g : ω → ℝ} {A : Finset (Finset ι)} {y : ι → ℝ}
  (F : Frame b v g A y)
include F

/-- The component of a point is unique. -/
theorem same {C D : Finset ι} (hC : C ∈ A) (hD : D ∈ A) {i : ι} (h : i ∈ C) (h' : i ∈ D) :
    C = D := by
  by_contra hn
  exact disjoint_left.mp (F.disj C hC D hD hn) h h'

theorem uniq {C : Finset ι} (hC : C ∈ A) {x : ω} {i j : ι} (hi : i ∈ C) (hj : j ∈ C)
    (h : ⟪v x,b i⟫ ≠ 1) (h' : ⟪v x,b j⟫ ≠ 1) : i = j := by
  obtain ⟨k,_,hu⟩ := F.one x C hC
  exact (hu i ⟨hi,h⟩).trans (hu j ⟨hj,h'⟩).symm

/-- The product at a missed point. -/
theorem value {C : Finset ι} (hC : C ∈ A) {x : ω} {i : ι} (hi : i ∈ C) (h : ⟪v x,b i⟫ ≠ 1) :
    y i * (1 - ⟪v x,b i⟫) = 1 := by
  have h1 : ∑ j ∈ C, y j * (1 - ⟪v x,b j⟫) = 1 := by
    have h2 : ∑ j ∈ C, y j * ⟪v x,b j⟫ = 0 := by
      have := congrArg (fun u => ⟪v x,u⟫) (F.zero C hC)
      simpa only [inner_sum,real_inner_smul_right,inner_zero_right] using this
    simp only [mul_sub,mul_one,sum_sub_distrib,F.sum C hC,h2,sub_zero]
  refine Eq.trans (sum_eq_single_of_mem (f := fun j => y j * (1 - ⟪v x,b j⟫)) i hi
    fun j hj hne => ?_).symm h1
  by_contra hh
  exact hne (F.uniq hC hj hi (fun he => hh (by rw [he]; ring)) h)

/-- Equal misses give equal products. -/
theorem agree {C : Finset ι} (hC : C ∈ A) {x x' : ω}
    (h : ∀ i ∈ C, ⟪v x,b i⟫ ≠ 1 → ⟪v x',b i⟫ ≠ 1) {i : ι} (hi : i ∈ C) :
    ⟪v x,b i⟫ = ⟪v x',b i⟫ := by
  by_cases h1 : ⟪v x,b i⟫ = 1
  · obtain ⟨k,⟨hk,hm⟩,_⟩ := F.one x C hC
    by_contra h2
    exact hm ((F.uniq hC hi hk (fun he => h2 (by rw [h1,he])) (h k hk hm)) ▸ h1)
  · have e1 := F.value hC hi h1
    have e2 := F.value hC hi (h i hi h1)
    have := F.pos C hC i hi
    have h3 : y i * (⟪v x',b i⟫ - ⟪v x,b i⟫) = 0 := by linear_combination e1 - e2
    linarith [(mul_eq_zero.mp h3).resolve_left this.ne']

/-- A component with two points is an antipodal pair. -/
theorem pair {C : Finset ι} (hC : C ∈ A) (h2 : C.card = 2) {i : ι} (hi : i ∈ C) :
    ∃ j ∈ C, j ≠ i ∧ C = {i,j} ∧ b j = -b i := by
  obtain ⟨p,q,hpq,hc⟩ := card_eq_two.mp h2
  have key : ∀ j ∈ C, j ≠ i → C = {i,j} → b j = -b i := by
    intro j hj hne he
    have hz := F.zero C hC
    have hh : ∑ k ∈ C, y k • b k = y i • b i + y j • b j := by
      conv_lhs => rw [he]
      exact sum_pair hne.symm
    rw [hh] at hz
    have h1 := congrArg (fun u => ⟪b i,u⟫) hz
    have h2 := congrArg (fun u => ⟪b j,u⟫) hz
    simp only [inner_add_right,real_inner_smul_right,inner_zero_right,F.unit] at h1 h2
    rw [real_inner_comm (b i) (b j)] at h2
    have hpi := F.pos C hC i hi
    have hpj := F.pos C hC j hj
    have hq : y i = y j := by
      have : (y i - y j) * (y i + y j) = 0 := by linear_combination y i * h1 - y j * h2
      linarith [(mul_eq_zero.mp this).resolve_right (by linarith)]
    rw [hq,← smul_add] at hz
    exact (eq_neg_of_add_eq_zero_right ((smul_eq_zero.mp hz).resolve_left hpj.ne'))
  rw [hc,mem_insert,mem_singleton] at hi
  rcases hi with rfl | rfl
  · have hj : q ∈ C := by simp [hc]
    exact ⟨q,hj,hpq.symm,hc,key q hj hpq.symm hc⟩
  · have hj : p ∈ C := by simp [hc]
    have he : C = {i,p} := by rw [hc,Finset.pair_comm]
    exact ⟨p,hj,hpq,he,key p hj hpq he⟩

theorem sign {C : Finset ι} (hC : C ∈ A) (h2 : C.card = 2) {i : ι} (hi : i ∈ C) (x : ω) :
    (⟪v x,b i⟫ = 1) ∨ ⟪v x,b i⟫ = -1 := by
  by_cases h : ⟪v x,b i⟫ = 1
  · exact Or.inl h
  · obtain ⟨j,hj,hne,_,hb⟩ := F.pair hC h2 hi
    have h1 : ⟪v x,b j⟫ = 1 := by
      by_contra h'
      exact hne (F.uniq hC hj hi h' h)
    rw [hb,inner_neg_right] at h1
    exact Or.inr (by linarith)

/-- Every outside point touches `d` points of the sphere. -/
theorem touched (x : ω) : d ≤ (univ.filter fun i => ⟪v x,b i⟫ = 1).card := by
  have h : (univ.filter fun i => ⟪v x,b i⟫ ≠ 1).card ≤ A.card := by
    have hex : ∀ i : {i // ⟪v x,b i⟫ ≠ 1}, ∃ C ∈ A, i.val ∈ C := by
      intro i
      by_contra! hn
      exact i.property (F.rest x i.val hn)
    choose f hf hm using hex
    have hinj : Function.Injective (fun i => (⟨f i,hf i⟩ : A)) := by
      intro i j he
      have he' : f i = f j := congrArg Subtype.val he
      exact Subtype.ext (F.uniq (hf i) (hm i) (he' ▸ hm j) i.property j.property)
    have := Fintype.card_le_of_injective _ hinj
    rwa [Fintype.card_subtype,Fintype.card_coe] at this
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset ι)) (p := fun i => ⟪v x,b i⟫ = 1)
  rw [card_univ,F.size] at h1
  change _ + (univ.filter fun i => ⟪v x,b i⟫ ≠ 1).card = _ at h1
  omega

theorem long (x : ω) : (d : ℝ) ≤ g x ^ 2 + 2 * g x := by
  have hK := F.touched x
  have hs : ⟪v x,∑ i ∈ univ.filter (fun i => ⟪v x,b i⟫ = 1), b i⟫ =
      (univ.filter fun i => ⟪v x,b i⟫ = 1).card := by
    rw [inner_sum,sum_congr rfl (g := fun _ => (1:ℝ)) fun i hi => (mem_filter.mp hi).2]
    simp
  have hn : ∀ K : Finset ι, ⟪∑ i ∈ K, b i,∑ i ∈ K, b i⟫ ≤ (K.card : ℝ) := by
    intro K
    calc _ = ∑ i ∈ K, ∑ j ∈ K, ⟪b i,b j⟫ := by
          rw [sum_inner]; exact sum_congr rfl fun i _ => inner_sum _ _ _
      _ ≤ ∑ i ∈ K, ∑ j ∈ K, (if i = j then (1:ℝ) else 0) := by
          refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
          split_ifs with h
          · rw [h,F.unit]
          · exact F.neg i j h
      _ = _ := by simp
  have hc := real_inner_mul_inner_self_le (v x) (∑ i ∈ univ.filter (fun i => ⟪v x,b i⟫ = 1), b i)
  rw [hs,F.norm] at hc
  have h2 := hn (univ.filter fun i => ⟪v x,b i⟫ = 1)
  have hd : (d : ℝ) ≤ (univ.filter fun i => ⟪v x,b i⟫ = 1).card := by exact_mod_cast hK
  have hg := F.gpos x
  rcases Nat.eq_zero_or_pos d with h0 | h0
  · subst h0; push_cast; positivity
  have h0' : (0:ℝ) < d := by exact_mod_cast h0
  nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ g x ^ 2 + 2 * g x by positivity)]

theorem big (hd : 9 ≤ d) (x : ω) : 2 < g x := by
  have h := F.long x
  have : (9:ℝ) ≤ d := by exact_mod_cast hd
  have := F.gpos x
  nlinarith

theorem far {x x' : ω} (h : x ≠ x') : ⟪v x - v x',v x - v x'⟫ = g x ^ 2 + g x' ^ 2 := by
  rw [inner_sub_left,inner_sub_right,inner_sub_right,F.norm,F.norm,F.touch x x' h,
    F.touch x' x h.symm]
  ring

/-- Two outside points with the same misses except at antipodal pairs differ in `g^2/2` pairs. -/
theorem repeated {x x' : ω} (h : x ≠ x')
    (hs : ∀ C ∈ A, C.card ≠ 2 → ∀ i ∈ C, ⟪v x,b i⟫ ≠ 1 → ⟪v x',b i⟫ ≠ 1) :
    let T := A.filter fun C => ∃ i ∈ C, ⟪v x,b i⟫ ≠ 1 ∧ ⟪v x',b i⟫ = 1
    g x = g x' ∧ g x ^ 2 = 2 * (T.card : ℝ) ∧ (∀ C ∈ T, C.card = 2) ∧
      ∀ w, w ≠ x → w ≠ x' → Even T.card := by
  intro T
  have hT : ∀ C ∈ T, C.card = 2 := by
    intro C hC
    obtain ⟨hm,i,hi,h1,h2⟩ := mem_filter.mp hC
    by_contra hn
    exact hs C hm hn i hi h1 h2
  have hex : ∀ C : T, ∃ i ∈ C.val, ⟪v x,b i⟫ ≠ 1 ∧ ⟪v x',b i⟫ = 1 :=
    fun C => (mem_filter.mp C.property).2
  choose f hf h1 h2 using hex
  have hA (C : T) : C.val ∈ A := (mem_filter.mp C.property).1
  have hx (C : T) : ⟪v x,b (f C)⟫ = -1 :=
    (F.sign (hA C) (hT _ C.property) (hf C) x).resolve_left (h1 C)
  have hd (C D : T) (hne : C ≠ D) : ⟪b (f C),b (f D)⟫ = 0 :=
    F.orth _ (hA C) _ (hf C) _ fun hh => hne (Subtype.ext (F.same (hA C) (hA D) hh (hf D)))
  have hD : v x - v x' = ∑ C : T, (-2 : ℝ) • b (f C) := by
    refine sub_eq_zero.mp (F.det _ fun k => ?_)
    rw [inner_sub_left,inner_sub_left,sum_inner]
    simp only [real_inner_smul_left]
    by_cases hk : ∃ C ∈ T, k ∈ C
    · obtain ⟨C,hC,hkC⟩ := hk
      rw [Fintype.sum_eq_single (⟨C,hC⟩ : T) fun D hne => by
        rw [F.orth _ (hA D) _ (hf D) k fun hh => hne (Subtype.ext (F.same (hA D) (hA ⟨C,hC⟩) hh hkC)),
          mul_zero]]
      obtain ⟨j,hj,hne,he,hb⟩ := F.pair (hA ⟨C,hC⟩) (hT C hC) (hf ⟨C,hC⟩)
      have hk' : k = f ⟨C,hC⟩ ∨ k = j := by
        have := hkC
        rw [show C = {f ⟨C,hC⟩,j} from he,mem_insert,mem_singleton] at this
        exact this
      rcases hk' with e | e
      · rw [e,hx,h2,F.unit]; norm_num
      · rw [e,hb,inner_neg_right,inner_neg_right,inner_neg_right,hx,h2,F.unit]; norm_num
    · push Not at hk
      rw [sum_eq_zero fun (D : T) _ => by
        rw [F.orth _ (hA D) _ (hf D) k (hk _ D.property),mul_zero]]
      by_cases hr : ∃ C ∈ A, k ∈ C
      · obtain ⟨C,hC,hkC⟩ := hr
        have : ∀ i ∈ C, ⟪v x,b i⟫ ≠ 1 → ⟪v x',b i⟫ ≠ 1 := fun i hi hm hn =>
          hk C (mem_filter.mpr ⟨hC,i,hi,hm,hn⟩) hkC
        rw [F.agree hC this hkC]; ring
      · push Not at hr
        rw [F.rest x k hr,F.rest x' k hr]; ring
  have hw (w : ω) : ⟪v x - v x',v w⟫ = -2 * ∑ C : T, ⟪v w,b (f C)⟫ := by
    rw [hD,sum_inner,mul_sum]
    exact sum_congr rfl fun C _ => by rw [real_inner_smul_left,real_inner_comm]
  have e1 := hw x
  have e2 := hw x'
  simp only [hx,h2] at e1 e2
  rw [inner_sub_left,F.norm,F.touch x' x h.symm] at e1
  rw [inner_sub_left,F.norm,F.touch x x' h] at e2
  simp only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] at e1 e2
  have hp := F.gpos x
  have hp' := F.gpos x'
  have hg : g x = g x' := by
    have : (g x - g x') * (g x + g x') = 0 := by nlinarith
    have := (mul_eq_zero.mp this).resolve_right (by linarith)
    linarith
  refine ⟨hg,by rw [hg] at e1 ⊢; linarith,hT,fun w hwx hwx' => ?_⟩
  have h3 := hw w
  rw [inner_sub_left,F.touch x w hwx.symm,F.touch x' w hwx'.symm,hg] at h3
  have h4 : ∑ C : T, ⟪v w,b (f C)⟫ = 0 := by linarith
  have h5 : ∀ C : T, ∃ k : ℤ, ⟪v w,b (f C)⟫ = 1 - 2 * k := by
    intro C
    rcases F.sign (hA C) (hT _ C.property) (hf C) w with e | e
    · exact ⟨0,by rw [e]; norm_num⟩
    · exact ⟨1,by rw [e]; norm_num⟩
  choose k hk using h5
  simp only [hk,sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,
    mul_one] at h4
  have h6 : (T.card : ℤ) = 2 * ∑ C : T, k C := by
    have : ((T.card : ℤ) : ℝ) = ((2 * ∑ C : T, k C : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have h7 : Even (T.card : ℤ) := ⟨∑ C : T, k C,by rw [h6]; ring⟩
  exact_mod_cast h7

end Frame
#print axioms Frame.repeated
end ContactProofs.PaperA
