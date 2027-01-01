/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FourFinite

/-! # Proposition `prop:square`: a flexible maximizer in odd square dimensions -/

open Classical Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {X : Finset (E d)}

/-- A trivial motion that vanishes on the core vanishes. -/
theorem trivial_zero {v : E d → E d} (hc : cross d ⊆ X) (hv : Trivial X v) (h0 : ∀ z ∈ cross d, v z = 0) :
    ∀ x ∈ X, v x = 0 := by
  obtain ⟨b,W,hW,h⟩ := hv
  have h1 : ∀ i, b = 0 ∧ W (axis i) = 0 := by
    intro i
    have m1 := mem_cross.mpr ⟨i,Or.inl rfl⟩
    have m2 := mem_cross.mpr ⟨i,Or.inr rfl⟩
    have e1 := (h _ (hc m1)).symm.trans (h0 _ m1)
    have e2 := (h _ (hc m2)).symm.trans (h0 _ m2)
    rw [map_neg] at e2
    have hb : (2:ℝ) • b = 0 := by
      have : b + W (axis i) + (b + -W (axis i)) = 0 := by rw [e1, e2, add_zero]
      rw [two_smul]
      calc b + b = b + W (axis i) + (b + -W (axis i)) := by abel
        _ = 0 := this
    have hb' := (smul_eq_zero.mp hb).resolve_left two_ne_zero
    exact ⟨hb',by rwa [hb', zero_add] at e1⟩
  intro x hx
  rw [h x hx]
  ext i
  have h2 : ⟪W x, axis i⟫ = 0 := by rw [skew_symm hW, (h1 i).2, inner_zero_right, neg_zero]
  rw [axis_inner] at h2
  have h3 : W x i = 0 := (mul_eq_zero.mp h2).resolve_left (by positivity)
  rw [(h1 i).1, zero_add, h3]; rfl

namespace Square

/-- The word with a free position `l` and negative signs on `S`. -/
def word (a : ℝ) (l : Fin d) (S : Finset (Fin d)) (k : Fin d) : ℝ :=
  if k = l then 0 else if k ∈ S then -a else a

theorem word_sq (a : ℝ) (l : Fin d) (S : Finset (Fin d)) : ∑ k, word a l S k ^ 2 = (d - 1) * a^2 := by
  rw [← add_sum_erase univ _ (mem_univ l)]
  have h : ∀ k ∈ univ.erase l, word a l S k ^ 2 = a^2 := by
    intro k hk
    rw [word, if_neg (ne_of_mem_erase hk)]
    split <;> ring
  have hd : 1 ≤ d := l.pos
  rw [sum_congr rfl h, sum_const, card_erase_of_mem (mem_univ l), card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub hd]
  simp [word]

theorem word_diff (a : ℝ) (l : Fin d) {S T : Finset (Fin d)} (hS : l ∉ S) (hT : l ∉ T) (h : Disjoint S T) :
    ∑ k, (word a l S k - word a l T k)^2 = (S.card + T.card) * (2*a)^2 := by
  have h1 : ∀ k, (word a l S k - word a l T k)^2 = if k ∈ S ∪ T then (2*a)^2 else 0 := by
    intro k
    by_cases hk : k = l
    · subst hk; simp [word, hS, hT]
    · by_cases h2 : k ∈ S
      · have h3 : k ∉ T := disjoint_left.mp h h2
        simp [word, hk, h2, h3]; ring
      · by_cases h3 : k ∈ T <;> simp [word, hk, h2, h3]
        ring
  rw [sum_congr rfl fun k _ => h1 k, ← sum_filter, sum_const, nsmul_eq_mul]
  have : univ.filter (fun k => k ∈ S ∪ T) = S ∪ T := by ext; simp
  rw [this, card_union_of_disjoint h]; push_cast; ring

variable (t : ℕ)

/-- The dimension `(2t+1)²`. -/
def dim : ℕ := (2*t+1)^2

theorem dim_eq : dim t = 4*t^2+4*t+1 := by unfold dim; ring

def last : Fin (dim t) := ⟨4*t^2+4*t,by rw [dim_eq]; omega⟩

def mask (i : Fin 4) : Finset (Fin (dim t)) := axisBlock (dim t) (i.val*t^2) ((i.val+1)*t^2)

theorem mask_card (i : Fin 4) : (mask t i).card = t^2 := by
  have hi := i.isLt
  rw [mask, block_card]
  · rw [add_mul, one_mul]; omega
  · rw [dim_eq]
    have : (i.val+1)*t^2 ≤ 4*t^2 := Nat.mul_le_mul_right _ (by omega)
    omega

theorem mask_last (ht : 1 ≤ t) (i : Fin 4) : last t ∉ mask t i := by
  have hi := i.isLt
  rw [mask, mem_block]
  have : (i.val+1)*t^2 ≤ 4*t^2 := Nat.mul_le_mul_right _ (by omega)
  simp only [last]
  omega

theorem mask_disjoint {i j : Fin 4} (h : i ≠ j) : Disjoint (mask t i) (mask t j) := by
  have key : ∀ i j : Fin 4, i < j → Disjoint (mask t i) (mask t j) := by
    intro i j hij
    rw [disjoint_left]
    intro k h1 h2
    rw [mask, mem_block] at h1 h2
    have : (i.val+1)*t^2 ≤ j.val*t^2 := Nat.mul_le_mul_right _ hij
    omega
  rcases lt_or_gt_of_ne h with h | h
  · exact key _ _ h
  · exact (key _ _ h).symm

/-- The four additions. -/
def point (i : Fin 4) : E (dim t) := site (word (1/(2*t)) (last t) (mask t i))

def config : Finset (E (dim t)) := cross (dim t) ∪ univ.image (point t)

variable {t} (ht : 2 ≤ t)
include ht

theorem word_height (i : Fin 4) : height (word (1/(2*t)) (last t) (mask t i)) = 1/(2*t) := by
  have h0 : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  rw [height, word_sq, dim_eq]
  push_cast
  field_simp
  ring

theorem word_abs (i : Fin 4) (k : Fin (dim t)) :
    |word (1/(2*t)) (last t) (mask t i) k| = if k = last t then 0 else 1/(2*(t:ℝ)) := by
  have h0 : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have : (0:ℝ) < 1/(2*t) := by positivity
  unfold word
  split
  · simp
  · split
    · rw [abs_neg, abs_of_pos this]
    · rw [abs_of_pos this]

theorem point_sep (i : Fin 4) : ∀ z ∈ cross (dim t), 1 ≤ dist (point t i) z := by
  refine (site_separated_iff _).mpr fun k => ?_
  rw [word_height ht, word_abs ht]
  split
  · positivity
  · exact le_rfl

theorem point_degree (i : Fin 4) : degree (cross (dim t)) (point t i) = dim t - 1 := by
  have h0 : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hd : 1 ≤ dim t := (last t).pos
  rw [point, degree_site hd ((site_separated_iff _).mp (point_sep ht i))]
  have : (univ.filter fun k => |word (1/(2*(t:ℝ))) (last t) (mask t i) k| =
      height (word (1/(2*t)) (last t) (mask t i))) = univ.erase (last t) := by
    ext k
    rw [mem_filter, word_height ht, word_abs ht, mem_erase]
    have : (0:ℝ) < 1/(2*t) := by positivity
    by_cases hk : k = last t
    · simp [hk]; omega
    · simp [hk]
  rw [this, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

theorem point_touch {i j : Fin 4} (h : i ≠ j) : dist (point t i) (point t j) = 1 := by
  have h0 : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  rw [contact_sq, point, point, site_dist_sq, word_diff _ _ (mask_last t (by omega) i) (mask_last t (by omega) j)
    (mask_disjoint t h), mask_card, mask_card]
  push_cast
  field_simp
  norm_num

theorem point_injective : Function.Injective (point t) := by
  intro i j h
  by_contra hij
  have := point_touch ht hij
  rw [h, dist_self] at this
  norm_num at this

theorem point_not_core (i : Fin 4) : point t i ∉ cross (dim t) := by
  intro h
  have := point_sep ht i _ h
  rw [dist_self] at this
  norm_num at this

omit ht in
theorem mem_config (x : E (dim t)) : x ∈ config t ↔ x ∈ cross (dim t) ∨ ∃ i, x = point t i := by
  simp only [config, mem_union, mem_image, mem_univ, true_and, eq_comm]

theorem config_card : (config t).card = 2*dim t+4 := by
  rw [config, card_union_of_disjoint, cross_card, card_image_of_injective _ (point_injective ht)]
  · simp
  · rw [disjoint_left]
    intro x h1 h2
    obtain ⟨i,_,rfl⟩ := mem_image.mp h2
    exact point_not_core ht i h1

theorem config_separated : Separated (config t) := by
  intro x hx y hy hne
  rcases (mem_config x).mp hx with h1 | ⟨i,rfl⟩ <;> rcases (mem_config y).mp hy with h2 | ⟨j,rfl⟩
  · exact cross_separated _ h1 h2 hne
  · rw [dist_comm]; exact point_sep ht j _ h1
  · exact point_sep ht i _ h2
  · exact (point_touch ht fun h : i = j => hne (by rw [h])).ge

theorem config_contacts : contacts (config t) = fourValue (dim t) := by
  have hc := four_count (point_injective ht) (point_not_core ht) mem_config
  have hT : ∀ i j : Fin 4, i ≠ j → (if dist (point t i) (point t j) = 1 then 1 else 0) = 1 := fun i j h =>
    if_pos (point_touch ht h)
  simp only [point_degree ht, hT 1 0 (by decide), hT 2 0 (by decide), hT 2 1 (by decide), hT 3 0 (by decide),
    hT 3 1 (by decide), hT 3 2 (by decide)] at hc
  have ho : ¬ Values.OddSquare (dim t) := by
    rintro ⟨m,_,hm⟩
    rw [dim_eq] at hm
    have : 4*t^2+4*t+1 = 4*(m*(m+1)) := by rw [hm]; ring
    omega
  rw [hc, fourValue, if_neg ho]
  obtain ⟨e,he⟩ : ∃ e, dim t = e+1 := ⟨4*t^2+4*t,dim_eq t⟩
  rw [he, Nat.add_sub_cancel]; ring

theorem big : 8 ≤ dim t := by rw [dim_eq]; nlinarith

/-- The motion of the additions along the free axis with speeds `β`. -/
def flex (t : ℕ) (β : Fin 4 → ℝ) (x : E (dim t)) : E (dim t) :=
  (∑ i, if x = point t i then β i else 0) • EuclideanSpace.single (last t) 1

theorem flex_point (β : Fin 4 → ℝ) (i : Fin 4) : flex t β (point t i) = β i • EuclideanSpace.single (last t) 1 := by
  unfold flex
  congr 1
  rw [sum_eq_single i]
  · simp
  · intro j _ hj
    exact if_neg fun h => hj (point_injective ht h).symm
  · simp

theorem flex_core (β : Fin 4 → ℝ) {z : E (dim t)} (hz : z ∈ cross (dim t)) : flex t β z = 0 := by
  unfold flex
  rw [sum_eq_zero, zero_smul]
  intro i _
  exact if_neg fun h => point_not_core ht i (by rw [← h]; exact hz)

omit ht in
theorem point_last (i : Fin 4) : point t i (last t) = 0 := by simp [point, word]

theorem core_last {i : Fin 4} {z : E (dim t)} (hz : z ∈ cross (dim t)) (h : dist (point t i) z = 1) :
    z (last t) = 0 := by
  have h0 : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hp : (0:ℝ) < 1/(2*t) := by positivity
  have hw : word (1/(2*(t:ℝ))) (last t) (mask t i) (last t) = 0 := by simp [word]
  obtain ⟨k,rfl | rfl⟩ := mem_cross.mp hz
  · by_cases hk : k = last t
    · rw [point, site_positive_contact, word_height ht, hk, hw] at h
      exact absurd h hp.ne
    · simp [axis_apply, Ne.symm hk]
  · by_cases hk : k = last t
    · rw [point, site_negative_contact, word_height ht, hk, hw] at h
      exact absurd h (by linarith)
    · simp [axis_apply, Ne.symm hk]

theorem flex_motion (β : Fin 4 → ℝ) : Motion (config t) (flex t β) := by
  have hin : ∀ (y : E (dim t)) (c : ℝ), y (last t) = 0 → ⟪y, c • EuclideanSpace.single (last t) (1:ℝ)⟫ = 0 := by
    intro y c hy
    rw [inner_smul_right, EuclideanSpace.inner_single_right]
    simp [hy]
  intro x hx y hy hxy
  rcases (mem_config x).mp hx with h1 | ⟨i,rfl⟩ <;> rcases (mem_config y).mp hy with h2 | ⟨j,rfl⟩
  · rw [flex_core ht β h1, flex_core ht β h2, sub_zero, inner_zero_right]
  · rw [flex_core ht β h1, flex_point ht, zero_sub, inner_neg_right, hin, neg_zero]
    rw [PiLp.sub_apply, point_last, core_last ht h1 (by rw [dist_comm]; exact hxy), sub_zero]
  · rw [flex_core ht β h2, flex_point ht, sub_zero, hin]
    rw [PiLp.sub_apply, point_last, core_last ht h2 hxy, sub_zero]
  · rw [flex_point ht, flex_point ht, ← sub_smul, hin]
    rw [PiLp.sub_apply, point_last, point_last, sub_zero]

/-- A motion that fixes the core moves the additions along the free axis. -/
theorem fixed_flex {v : E (dim t) → E (dim t)} (hv : Motion (config t) v) (h0 : ∀ z ∈ cross (dim t), v z = 0) :
    ∀ x ∈ config t, v x = flex t (fun i => v (point t i) (last t)) x := by
  have ht0 : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  intro x hx
  rcases (mem_config x).mp hx with h1 | ⟨i,rfl⟩
  · rw [h0 x h1, flex_core ht _ h1]
  rw [flex_point ht]
  set w := word (1/(2*(t:ℝ))) (last t) (mask t i) with hw
  have hup : up (point t i) = w := by
    ext k
    have : Real.sqrt 2 ≠ 0 := by positivity
    rw [up, point, site_apply]; field_simp; rfl
  have hh : height (up (point t i)) = 1/(2*t) := by rw [hup]; exact word_height ht i
  have hpos : (0:ℝ) < 1/(2*t) := by positivity
  have key : ∀ k, k ≠ last t → w k * up (v (point t i)) k = 1/(2*t) * (w ⬝ᵥ up (v (point t i))) := by
    intro k hk
    obtain ⟨σ,hσ,h2,h3,_⟩ := pole_equations (x := point t i) (u := v (point t i)) (w := 0) (k := k)
      (by rw [hh, hup, word_abs ht, if_neg hk]) (by rw [hh]; exact hpos) (by
        intro z hz h
        have := hv _ hx z ((mem_config z).mpr (Or.inl hz)) h
        rwa [h0 z hz, sub_zero] at this)
    rw [hup] at h2 h3
    rw [← hup, hh, hup] at h2
    rw [h3, h2]; ring
  have hsum : w ⬝ᵥ up (v (point t i)) = 0 := by
    have h2 : w ⬝ᵥ up (v (point t i)) = (dim t - 1) * (1/(2*t) * (w ⬝ᵥ up (v (point t i)))) := by
      conv_lhs => rw [dotProduct, ← add_sum_erase univ _ (mem_univ (last t))]
      rw [sum_congr rfl fun k hk => key k (ne_of_mem_erase hk), sum_const, card_erase_of_mem (mem_univ _),
        card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (last t).pos]
      simp [hw, word]
    have hdim : (dim t : ℝ) = 4*t^2+4*t+1 := by exact_mod_cast dim_eq t
    generalize w ⬝ᵥ up (v (point t i)) = z at h2 ⊢
    rw [hdim] at h2
    field_simp at h2
    have h3 : z * (2*t*(2*t+1)) = 0 := by linear_combination -h2
    exact (mul_eq_zero.mp h3).resolve_right (by positivity)
  ext k
  by_cases hk : k = last t
  · subst hk; simp
  · have h2 := key k hk
    rw [hsum, mul_zero] at h2
    have h3 : w k ≠ 0 := by
      intro h
      have := word_abs ht i k
      rw [if_neg hk, ← hw, h, abs_zero] at this
      exact hpos.ne this
    have h4 := (mul_eq_zero.mp h2).resolve_left h3
    have h5 : v (point t i) k = 0 := (mul_eq_zero.mp h4).resolve_left (by positivity)
    simp [h5, hk]

/-- The motions modulo trivial motions form a space of dimension four, with coordinates `β`. -/
theorem flex_space (v : E (dim t) → E (dim t)) (hv : Motion (config t) v) :
    ∃! β : Fin 4 → ℝ, Trivial (config t) fun x => v x - flex t β x := by
  have hd := big ht
  have hc : cross (dim t) ⊆ config t := subset_union_left
  obtain ⟨b,W,hW,he⟩ := cross_motion (by omega) v fun a ha c hc' => hv a (hc ha) c (hc hc')
  have h1 := hv.sub_trivial b W hW
  have h2 := fixed_flex ht h1 fun z hz => by rw [he z hz, sub_self]
  refine ⟨fun i => (v (point t i) - (b + W (point t i))) (last t),⟨b,W,hW,fun x hx => ?_⟩,?_⟩
  · change v x - flex t _ x = _
    rw [← h2 x hx]; abel
  · intro β ⟨b',W',hW',h3⟩
    have h4 : Trivial (config t) fun x => flex t β x - flex t (fun i => (v (point t i) - (b + W (point t i))) (last t)) x := by
      refine ⟨b - b',W - W',fun x => ?_,fun x hx => ?_⟩
      · rw [LinearMap.sub_apply, inner_sub_left, hW, hW', sub_zero]
      · have e1 := h2 x hx
        have e2 := h3 x hx
        simp only at e1 e2 ⊢
        rw [← e1, show flex t β x = v x - (b' + W' x) by rw [← e2]; abel, LinearMap.sub_apply]
        abel
    have h5 := trivial_zero hc h4 fun z hz => by simp only [flex_core ht _ hz, sub_self]
    ext i
    have h6 := h5 _ ((mem_config _).mpr (Or.inr ⟨i,rfl⟩))
    simp only [flex_point ht, ← sub_smul] at h6
    exact sub_eq_zero.mp ((smul_eq_zero.mp h6).resolve_right (by simp))

theorem config_core : ContainsCross (config t) :=
  ⟨IsometryEquiv.refl _,fun z hz => by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact mem_union_left _ hy⟩

theorem config_not_rigid : ¬ Rigid (config t) := by
  intro h
  have h1 := flex_motion ht fun _ => 1
  have h2 := trivial_zero (X := config t) subset_union_left (h _ h1) (fun z hz => flex_core ht _ hz) _
    ((mem_config _).mpr (Or.inr ⟨0,rfl⟩))
  rw [flex_point ht, one_smul] at h2
  have := congrFun (congrArg (fun x : E (dim t) => x.ofLp) h2) (last t)
  simp at this

/-- Proposition `prop:square`. -/
theorem square_example : (config t).card = 2*dim t+4 ∧ Separated (config t) ∧ contacts (config t) = fourValue (dim t) ∧
    IsMaxContacts (dim t) (2*dim t+4) (fourValue (dim t)) ∧ SecondRigid (config t) ∧ ¬ Rigid (config t) ∧
    (∀ β, Motion (config t) (flex t β)) ∧
    (∀ v, Motion (config t) v → ∃! β : Fin 4 → ℝ, Trivial (config t) fun x => v x - flex t β x) ∧
    ∀ α : ℝ, 1/2 < α → ¬ Works α (dim t) (2*dim t+4) (fourValue (dim t)) := by
  have h2 := four_second (big ht) (config_card ht) (config_separated ht) (config_core ht) (config_contacts ht)
  refine ⟨config_card ht,config_separated ht,config_contacts ht,four_max (big ht),h2,config_not_rigid ht,
    flex_motion ht,flex_space ht,fun α hα => ?_⟩
  exact slow_of_second (n := 2*dim t+3) (config_card ht) (config_separated ht) (config_contacts ht) h2
    (config_not_rigid ht) hα

end Square

/-- The best displacement exponent at `2d+4` points for every `d ≥ 18`: it is one unless `d` is an
odd square, and `1/2` for odd squares. -/
theorem four_exponent (hd : 18 ≤ d) :
    ((¬ ∃ s : ℕ, Odd s ∧ d = s^2) → Works 1 d (2*d+4) (fourValue d)) ∧
    ((∃ s : ℕ, Odd s ∧ d = s^2) → Works (1/2) d (2*d+4) (fourValue d) ∧
      ∀ α : ℝ, 1/2 < α → ¬ Works α d (2*d+4) (fourValue d)) := by
  refine ⟨four_one hd,?_⟩
  rintro ⟨s,⟨t,rfl⟩,rfl⟩
  refine ⟨four_half hd,(Square.square_example (t := t) ?_).2.2.2.2.2.2.2.2⟩
  by_contra! h
  have : (2*t+1)^2 ≤ 3^2 := Nat.pow_le_pow_left (by omega) 2
  omega

#print axioms Square.square_example
#print axioms four_exponent

end ContactProofs.PaperA
