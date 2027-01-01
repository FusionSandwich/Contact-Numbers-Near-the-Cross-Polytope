/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.ManyUpper
import ContactProofs.PaperA.Triangle
import ContactProofs.PaperA.HybridBounds
import ContactProofs.PaperA.AddClique

/-! # Four additions to the core, in every dimension from eight on

The maximum at `2d+4` points among configurations containing the core. -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ}

/-! ### Three sets of negative positions -/

/-- The positions with number in `[a,b)`. -/
def axisBlock (d a b : ℕ) : Finset (Fin d) := univ.filter fun i => a ≤ i.val ∧ i.val < b

theorem mem_block {a b : ℕ} {i : Fin d} : i ∈ axisBlock d a b ↔ a ≤ i.val ∧ i.val < b := by
  simp [axisBlock]

theorem block_card {a b : ℕ} (hb : b ≤ d) : (axisBlock d a b).card = b-a := by
  have h : (axisBlock d a b).map Fin.valEmbedding = Ico a b := by
    ext n
    simp only [mem_map,mem_block,Fin.valEmbedding_apply,mem_Ico]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact hi
    · intro hn
      exact ⟨⟨n,by omega⟩,hn,rfl⟩
  rw [← card_map Fin.valEmbedding,h,Nat.card_Ico]

theorem hamming_inter (s t : Finset (Fin d)) :
    hamming s t + 2*(s ∩ t).card = s.card + t.card := by
  have hd : Disjoint (s \ t) (t \ s) := by
    rw [disjoint_left]
    intro i hi hj
    exact (mem_sdiff.mp hj).2 (mem_sdiff.mp hi).1
  rw [hamming,card_union_of_disjoint hd]
  have h₁ := card_sdiff_add_card_inter s t
  have h₂ := card_sdiff_add_card_inter t s
  rw [inter_comm t s] at h₂
  omega

/-- Three sets of the same size with small pairwise intersections, away from one position. -/
theorem three_words (h t : ℕ) (ht : 2*t ≤ h) (hd : 3*(h-t)+1 ≤ d) (e : Fin d) (he : e.val = 0) :
    ∃ s : Fin 3 → Finset (Fin d), (∀ i, e ∉ s i) ∧ (∀ i, (s i).card = h) ∧
      ∀ i l, i ≠ l → 2*(h-t) ≤ hamming (s i) (s l) := by
  let a := axisBlock d 1 (1+h)
  let b := axisBlock d (1+h-t) (1+2*h-t)
  let c := axisBlock d (1+2*h-2*t) (1+3*h-3*t) ∪ axisBlock d 1 (1+t)
  have ha : a.card = h := by unfold a; rw [block_card (by omega)]; omega
  have hb : b.card = h := by unfold b; rw [block_card (by omega)]; omega
  have hc : c.card = h := by
    unfold c
    rw [card_union_of_disjoint,block_card (by omega),block_card (by omega)]
    · omega
    · rw [disjoint_left]
      intro i hi hj
      rw [mem_block] at hi hj
      omega
  have hab : (a ∩ b).card ≤ t := by
    have : a ∩ b ⊆ axisBlock d (1+h-t) (1+h) := by
      intro i hi
      simp only [a,b,mem_inter,mem_block] at hi ⊢
      omega
    refine (card_le_card this).trans ?_
    rw [block_card (by omega)]
    omega
  have hac : (a ∩ c).card ≤ t := by
    have : a ∩ c ⊆ axisBlock d 1 (1+t) := by
      intro i hi
      simp only [a,c,mem_inter,mem_union,mem_block] at hi ⊢
      omega
    refine (card_le_card this).trans ?_
    rw [block_card (by omega)]
    omega
  have hbc : (b ∩ c).card ≤ t := by
    have : b ∩ c ⊆ axisBlock d (1+2*h-2*t) (1+2*h-t) := by
      intro i hi
      simp only [b,c,mem_inter,mem_union,mem_block] at hi ⊢
      omega
    refine (card_le_card this).trans ?_
    rw [block_card (by omega)]
    omega
  have key (x y : Finset (Fin d)) (hx : x.card = h) (hy : y.card = h)
      (hxy : (x ∩ y).card ≤ t) : 2*(h-t) ≤ hamming x y := by
    have := hamming_inter x y
    omega
  refine ⟨![a,b,c],?_,?_,?_⟩
  · intro i
    fin_cases i <;> simp [a,b,c,mem_block,he] <;> omega
  · intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  · intro i l hil
    fin_cases i <;> fin_cases l
    · exact absurd rfl hil
    · exact key _ _ ha hb hab
    · exact key _ _ ha hc hac
    · exact key _ _ hb ha (by rw [inter_comm]; exact hab)
    · exact absurd rfl hil
    · exact key _ _ hb hc hbc
    · exact key _ _ hc ha (by rw [inter_comm]; exact hac)
    · exact key _ _ hc hb (by rw [inter_comm]; exact hbc)
    · exact absurd rfl hil

/-! ### The two constructions -/

/-- The companion of three caps with pairwise distances above one. -/
theorem lower_four_nonintegral (hd : 8 ≤ d) (ho : ¬ Values.OddSquare d) :
    2*d^2+2*d+2 ∈ contactCounts d (2*d+4) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  let e : Fin d := ⟨0,by omega⟩
  let h := ⌊threshold d⌋₊
  let t := (h-1)/2
  obtain ⟨h1,_,hw⟩ := threshold_floor (show 5 ≤ d by omega) ho
  have hfit : 3*(h-t)+1 ≤ d := by
    have hb : 3*(h+2) ≤ 2*(d-1) := by
      have hr : 3 ≤ capRoot d := by
        have hd' : (8:ℝ) ≤ d := by exact_mod_cast hd
        have := root_gt_one hd1
        nlinarith [root_sq d]
      have hh : (h:ℝ) < threshold d := hw.2
      rw [threshold_eq] at hh
      have h' : 3*((h:ℝ)+2) ≤ 2*((d:ℝ)-1) := by nlinarith [root_sq d]
      have hc : ((3*(h+2):ℕ):ℝ) ≤ ((2*(d-1):ℕ):ℝ) := by
        push_cast [Nat.cast_sub hd1]
        exact h'
      exact_mod_cast hc
    omega
  obtain ⟨s,hs,hc,hh⟩ := three_words h t (by omega) hfit e rfl
  have hfar (i l : Fin 3) (hil : i ≠ l) : 1 < dist (cap (s i)) (cap (s l)) := by
    have hl := hh i l hil
    have hb : threshold d < (hamming (s i) (s l) : ℝ) := by
      have h₁ : h+1 ≤ hamming (s i) (s l) := by omega
      have h₂ : (h:ℝ)+1 ≤ (hamming (s i) (s l) : ℝ) := by exact_mod_cast h₁
      have h₃ : threshold d - 1 < (h:ℝ) := hw.1
      linarith
    exact lt_of_le_of_ne ((cap_sep_iff hd1 _ _).mpr hb.le)
      (fun he => hb.ne ((cap_contact_iff hd1 _ _).mp he.symm))
  have ht (i : Fin 3) : dist (hybrid e h) (cap (s i)) = 1 := by
    have := hybrid_contact hd2 e (s i) (hs i)
    rwa [hc i] at this
  let X := insert (cap (s 2)) (cross d)
  obtain ⟨hn,hX,he⟩ := add_point (cross_separated d) (cap_separated hd1 (s 2))
  have hx (i : Fin 3) (hi : i ≠ 2) : ∀ a ∈ X, 1 ≤ dist (cap (s i)) a := by
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact (hfar i 2 hi).le
    · exact cap_separated hd1 _ a ha
  have hz : ∀ a ∈ X, 1 ≤ dist (hybrid e h) a := by
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact (ht 2).ge
    · exact hybrid_separated hd2 hw e a ha
  have hf := fresh (cap_separated hd1 (s 2))
  have hr := triple_counts hX (hx 0 (by decide)) (hx 1 (by decide)) hz
    (hfar 0 1 (by decide)).le (ht 0) (ht 1)
  rw [if_neg (hfar 0 1 (by decide)).ne',he,hn,degree_insert hf,degree_insert hf,
    degree_insert hf,if_neg (hfar 0 2 (by decide)).ne',if_neg (hfar 1 2 (by decide)).ne',
    if_pos (ht 2),cap_degree hd1,cap_degree hd1,cap_degree hd1,hybrid_degree hd2 hw e,
    cross_card,cross_contacts] at hr
  have h2 := core_plus_two hd1
  have hv : 2*d*(d-1)+d+(0+d)+(0+d)+(1+(d-1))+0+2 = 2*d^2+2*d+2 := by omega
  rwa [hv] at hr

/-- Four touching caps, for an integral threshold. -/
theorem lower_four_integral (hd : 8 ≤ d) (ho : Values.OddSquare d) :
    2*d^2+2*d+6 ∈ contactCounts d (2*d+4) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨m,hm,rfl⟩ := ho
  have hm2 : m*m = m^2 := by ring
  let s : Fin 4 → Finset (Fin (4*m*(m+1))) := fun i =>
    axisBlock _ (i.val*m^2) ((i.val+1)*m^2)
  have hfit (i : Fin 4) : (i.val+1)*m^2 ≤ 4*m*(m+1) := by
    have := i.isLt
    nlinarith
  have hc (i : Fin 4) : (s i).card = m^2 := by
    unfold s
    rw [block_card (hfit i),Nat.add_mul,one_mul,Nat.add_sub_cancel_left]
  have hdis (i l : Fin 4) (hil : i ≠ l) : Disjoint (s i) (s l) := by
    rw [disjoint_left]
    intro a ha hb
    simp only [s,mem_block] at ha hb
    have hne : i.val ≠ l.val := fun h => hil (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := Nat.mul_le_mul_right (m^2) (show i.val+1 ≤ l.val from h)
      omega
    · have := Nat.mul_le_mul_right (m^2) (show l.val+1 ≤ i.val from h)
      omega
  have hdist (i l : Fin 4) (hil : i ≠ l) : dist (cap (s i)) (cap (s l)) = 1 := by
    rw [cap_contact_iff hd1,hamming_disjoint (hdis i l hil),hc,hc,← two_mul]
    exact threshold_odd m
  have hv := clique_lower (a := 0) hd1 (fun i => cap (s i)) (fun i => cap_separated hd1 _)
    hdist (fun i => by rw [cap_degree hd1,add_zero])
    (by rw [manyLoss,if_pos ⟨m,hm,rfl⟩])
  rw [manyValue,manyLoss,if_pos ⟨m,hm,rfl⟩,show Nat.choose 4 2 = 6 by decide] at hv
  have h2 := core_plus_two hd1
  generalize 4*m*(m+1) = d at *
  have hh : 2*d*(d-1)+4*d+6-0 = 2*d^2+2*d+6 := by omega
  rwa [hh] at hv

/-! ### The value from containment -/

def fourValue (d : ℕ) : ℕ := if Values.OddSquare d then 2*d^2+2*d+6 else 2*d^2+2*d+2

theorem fourValue_eq (hd : 1 ≤ d) : manyValue d 4 = fourValue d := by
  have h2 := core_plus_two hd
  rw [manyValue,manyLoss,fourValue,show Nat.choose 4 2 = 6 by decide]
  split
  · omega
  · rw [if_neg (by omega)]
    omega

theorem lower_four (hd : 8 ≤ d) : fourValue d ∈ contactCounts d (2*d+4) := by
  unfold fourValue
  split
  · exact lower_four_integral hd ‹_›
  · exact lower_four_nonintegral hd ‹_›

/-- The maximum among configurations containing the core. -/
theorem core_four_upper (hd : 8 ≤ d) {X : Finset (E d)} (hn : X.card = 2*d+4)
    (hX : Separated X) (hc : ContainsCross X) : contacts X ≤ fourValue d := by
  by_contra! he
  rw [← fourValue_eq (by omega)] at he
  have hb := many_core_cost many_triangle hd hn hX hc
  rw [noncontacts,hn,many_balance (by omega)] at hb
  omega

/-- For the value at `2d+4` points it is enough to find the core in every configuration with
at most `5d+3` noncontacts, or `5d-1` for an integral threshold. -/
theorem four_of_containment (hd : 8 ≤ d)
    (h : ∀ X : Finset (E d), X.card = 2*d+4 → Separated X → noncontacts X ≤ 5*d+3 →
      (Values.OddSquare d → noncontacts X < 5*d) → ContainsCross X) :
    IsMaxContacts d (2*d+4) (fourValue d) := by
  refine ⟨lower_four hd,?_⟩
  rintro k ⟨X,hn,hX,rfl⟩
  by_contra! he
  refine absurd (core_four_upper hd hn hX ?_) (by omega)
  have hv := fourValue_eq (show 1 ≤ d by omega)
  have hb := many_balance (d := d) (by omega) 4
  have hle := contacts_le_choose X
  rw [hn] at hle
  have hk : noncontacts X < 5*d + manyLoss d 4 := by
    rw [noncontacts,hn]
    omega
  refine h X hn hX ?_ ?_
  · have := manyLoss_le d 4
    omega
  · intro ho
    rwa [manyLoss,if_pos ho,add_zero] at hk

#print axioms core_four_upper
#print axioms four_of_containment
end ContactProofs.PaperA
