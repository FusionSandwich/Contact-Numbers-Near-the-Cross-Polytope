/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FourCore

/-! # Corollary `cor:corefour`

For every `d ≥ 8` the value at `2d+4` points is attained by a configuration that contains the
regular cross-polytope, and no such configuration does better. -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {X : Finset (E d)} {x y z : E d}

/-- The contact counts of the separated sets of `n` points that contain `X`. -/
def overCounts (X : Finset (E d)) (n : ℕ) : Set ℕ :=
  {e | ∃ Y, X ⊆ Y ∧ Y.card = n ∧ Separated Y ∧ contacts Y = e}

/-- The final addition touches both of the first two. -/
theorem triple_over (hX : Separated X) (hx : ∀ a ∈ X, 1 ≤ dist x a)
    (hy : ∀ a ∈ X, 1 ≤ dist y a) (hz : ∀ a ∈ X, 1 ≤ dist z a)
    (hxy : 1 ≤ dist x y) (hzx : dist z x = 1) (hzy : dist z y = 1) :
    contacts X + degree X x + degree X y + degree X z +
      (if dist x y = 1 then 1 else 0) + 2 ∈ overCounts X (X.card + 3) := by
  obtain ⟨h1, h2, h3⟩ := pair_spec hX hx hy hxy
  have hz' : ∀ a ∈ insert y (insert x X), 1 ≤ dist z a := by
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact hzy.ge
    rcases mem_insert.mp ha with rfl | ha
    · exact hzx.ge
    · exact hz a ha
  have hy' : y ∉ insert x X := by
    intro h
    rcases mem_insert.mp h with he | h
    · rw [he, dist_self] at hxy
      norm_num at hxy
    · exact fresh hy h
  obtain ⟨h4, h5, h6⟩ := add_point h2 hz'
  refine ⟨_, ((subset_insert _ _).trans (subset_insert _ _)).trans (subset_insert _ _),
    by rw [h4, h1], h5, ?_⟩
  rw [h6, h3, degree_insert hy', degree_insert (fresh hx), ite_eq_left hzy,
    ite_eq_left hzx]
  omega

theorem clique_over {j a : ℕ} (hd : 1 ≤ d) (x : Fin j → E d)
    (hsep : ∀ i, ∀ z ∈ cross d, 1 ≤ dist (x i) z)
    (hcl : ∀ i l, i ≠ l → dist (x i) (x l) = 1)
    (ha : ∀ i, degree (cross d) (x i) + a = d)
    (hl : manyLoss d j = j*a) : manyValue d j ∈ overCounts (cross d) (2*d+j) := by
  have hi := (image_packing (p := x) (fun i l h => (hcl i l h).ge)).1
  let T := univ.image x
  have ht : T.card = j := (card_image_of_injective _ hi).trans (by simp)
  have hsep' (y : E d) (hy : y ∈ T) : ∀ z ∈ cross d, 1 ≤ dist y z := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact hsep i
  have hcl' (y : E d) (hy : y ∈ T) (z : E d) (hz : z ∈ T) (hne : y ≠ z) : dist y z = 1 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    obtain ⟨l,_,rfl⟩ := mem_image.mp hz
    exact hcl i l (fun e => hne (congrArg x e))
  have hm (y : E d) (hy : y ∈ T) : misses (cross d) y = d+a := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    have h := degree_add_misses (cross d) (x i)
    rw [cross_card] at h
    have := ha i
    omega
  obtain ⟨hn,hs,he⟩ := add_clique (cross_separated d) hsep' hcl' hm
  rw [cross_card,ht] at hn
  have hc : noncontacts (cross d) = d := by
    rw [noncontacts,cross_card,cross_contacts]
    have h : (2*d).choose 2 = 2*d*(d-1)+d := by simpa using many_choose hd 0
    omega
  rw [hc,ht] at he
  have hcost : noncontacts (cross d ∪ T) = (j+1)*d + manyLoss d j := by rw [he,hl]; ring
  refine ⟨_,subset_union_left,hn,hs,?_⟩
  rw [noncontacts,hn,many_balance hd] at hcost
  have hpos : 0 < (j+1)*d := Nat.mul_pos (by omega) hd
  omega

theorem core_four_nonintegral (hd : 8 ≤ d) (ho : ¬ Values.OddSquare d) :
    2*d^2+2*d+2 ∈ overCounts (cross d) (2*d+4) := by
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
  have hr := triple_over hX (hx 0 (by decide)) (hx 1 (by decide)) hz
    (hfar 0 1 (by decide)).le (ht 0) (ht 1)
  rw [if_neg (hfar 0 1 (by decide)).ne',he,hn,degree_insert hf,degree_insert hf,
    degree_insert hf,if_neg (hfar 0 2 (by decide)).ne',if_neg (hfar 1 2 (by decide)).ne',
    if_pos (ht 2),cap_degree hd1,cap_degree hd1,cap_degree hd1,hybrid_degree hd2 hw e,
    cross_card,cross_contacts] at hr
  have h2 := core_plus_two hd1
  have hv : 2*d*(d-1)+d+(0+d)+(0+d)+(1+(d-1))+0+2 = 2*d^2+2*d+2 := by omega
  rw [hv] at hr
  obtain ⟨Y,h3,h4⟩ := hr
  exact ⟨Y,(subset_insert _ _).trans h3,h4⟩

/-- Four touching caps, for an integral threshold. -/
theorem core_four_integral (hd : 8 ≤ d) (ho : Values.OddSquare d) :
    2*d^2+2*d+6 ∈ overCounts (cross d) (2*d+4) := by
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
  have hv := clique_over (a := 0) hd1 (fun i => cap (s i)) (fun i => cap_separated hd1 _)
    hdist (fun i => by rw [cap_degree hd1,add_zero])
    (by rw [manyLoss,if_pos ⟨m,hm,rfl⟩])
  rw [manyValue,manyLoss,if_pos ⟨m,hm,rfl⟩,show Nat.choose 4 2 = 6 by decide] at hv
  have h2 := core_plus_two hd1
  generalize 4*m*(m+1) = d at *
  have hh : 2*d*(d-1)+4*d+6-0 = 2*d^2+2*d+6 := by omega
  rwa [hh] at hv

/-- Corollary `cor:corefour`. -/
theorem core_four_value (hd : 8 ≤ d) :
    IsGreatest {e | ∃ X : Finset (E d), X.card = 2*d+4 ∧ Separated X ∧ ContainsCross X ∧
      contacts X = e} (fourValue d) := by
  constructor
  · have h : fourValue d ∈ overCounts (cross d) (2*d+4) := by
      unfold fourValue
      split
      · exact core_four_integral hd ‹_›
      · exact core_four_nonintegral hd ‹_›
    obtain ⟨Y,h1,h2,h3,h4⟩ := h
    exact ⟨Y,h2,h3,(containsCross_iff _).mpr ⟨_,h1,Congruent.refl _⟩,h4⟩
  · rintro _ ⟨X,h1,h2,h3,rfl⟩
    exact core_four_upper hd h1 h2 h3

#print axioms core_four_value
end ContactProofs.PaperA
