/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.TripleMasks
import ContactProofs.PaperA.ManyUpper
import ContactProofs.PaperA.ManyTriangle
import ContactProofs.PaperA.Triangle
import ContactProofs.PaperA.UniqueCore
import ContactProofs.PaperA.RigidityList

/-! # The models at `2d+3` points -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d l k : ℕ} {X Y : Finset (E d)}

/-- Three points added to the regular cross-polytope. -/
def triple (x y z : E d) : Finset (E d) := insert z (completion x y)

/-- The index zero denotes three pairwise touching caps, which occur exactly when `d+1` is an odd
square. A positive index `l` denotes two caps at Hamming distance `2l` with one common companion.
Both sign masks have the size of the integral part of the threshold and avoid the free axis. -/
def TripleModel (l : ℕ) (x y z : E d) : Prop :=
  (l = 0 ∧ Values.OddSquare d ∧ ∃ s t u : Finset (Fin d), x = cap s ∧ y = cap t ∧ z = cap u ∧
    dist (cap s) (cap t) = 1 ∧ dist (cap s) (cap u) = 1 ∧ dist (cap t) (cap u) = 1) ∨
  (¬ Values.OddSquare d ∧ threshold d < 2*l ∧ ∃ (e : Fin d) (s t : Finset (Fin d)),
    e ∉ s ∧ e ∉ t ∧ s.card = ⌊threshold d⌋₊ ∧ t.card = ⌊threshold d⌋₊ ∧ hamming s t = 2*l ∧
    x = cap s ∧ y = cap t ∧ z = hybrid e ⌊threshold d⌋₊)

def HasTriple (l : ℕ) (X : Finset (E d)) : Prop :=
  ∃ x y z : E d, TripleModel l x y z ∧ Congruent (triple x y z) X

def tripleIndices (d : ℕ) : Finset ℕ :=
  if Values.OddSquare d then {0} else Ioc (⌊threshold d⌋₊ / 2) ⌊threshold d⌋₊

theorem floor_window (hd : 5 ≤ d) (ho : ¬ Values.OddSquare d) :
    threshold d - 1 < ⌊threshold d⌋₊ ∧ (⌊threshold d⌋₊ : ℝ) < threshold d := by
  refine ⟨by linarith [Nat.lt_floor_add_one (threshold d)],?_⟩
  refine lt_of_le_of_ne (Nat.floor_le (threshold_pos (by omega)).le) fun hc => ?_
  exact ho ((threshold_integral (by omega)).mp ⟨_,hc.symm⟩)

theorem index_iff (hd : 5 ≤ d) (ho : ¬ Values.OddSquare d) :
    threshold d < 2*l ↔ ⌊threshold d⌋₊ / 2 < l := by
  obtain ⟨h1,h2⟩ := floor_window hd ho
  constructor
  · intro h
    have : (⌊threshold d⌋₊ : ℝ) < 2*l := h2.trans h
    have : ⌊threshold d⌋₊ < 2*l := by exact_mod_cast this
    omega
  · intro h
    have : ⌊threshold d⌋₊ + 1 ≤ 2*l := by omega
    have : (⌊threshold d⌋₊ : ℝ) + 1 ≤ 2*l := by exact_mod_cast this
    linarith

theorem TripleModel.index {x y z : E d} (h : TripleModel l x y z) (hd : 5 ≤ d) :
    l ∈ tripleIndices d := by
  rcases h with ⟨rfl,ho,_⟩ | ⟨ho,hl,e,s,t,_,_,hs,ht,hh,_⟩
  · simp [tripleIndices,ho]
  · rw [tripleIndices,if_neg ho,mem_Ioc]
    have := hamming_inter s t
    exact ⟨(index_iff hd ho).mp hl,by omega⟩

/-! ### Contact counts -/

theorem triple_spec {x y z : E d} (hx : ∀ a ∈ cross d, 1 ≤ dist x a)
    (hy : ∀ a ∈ cross d, 1 ≤ dist y a) (hz : ∀ a ∈ cross d, 1 ≤ dist z a)
    (hxy : 1 ≤ dist x y) (hzx : dist z x = 1) (hzy : dist z y = 1) :
    (triple x y z).card = 2*d+3 ∧ Separated (triple x y z) ∧
    contacts (triple x y z) = 2*d*(d-1) + degree (cross d) x + degree (cross d) y +
      degree (cross d) z + (if dist x y = 1 then 1 else 0) + 2 := by
  obtain ⟨h1, h2, h3⟩ := pair_spec (cross_separated d) hx hy hxy
  have hz' : ∀ a ∈ insert y (insert x (cross d)), 1 ≤ dist z a := by
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact hzy.ge
    rcases mem_insert.mp ha with rfl | ha
    · exact hzx.ge
    · exact hz a ha
  have hy' : y ∉ insert x (cross d) := by
    intro h
    rcases mem_insert.mp h with he | h
    · rw [he, dist_self] at hxy
      norm_num at hxy
    · exact fresh hy h
  obtain ⟨h4, h5, h6⟩ := add_point h2 hz'
  refine ⟨by rw [triple, completion, h4, h1, cross_card], h5, ?_⟩
  rw [triple, completion, h6, h3, degree_insert hy', degree_insert (fresh hx), if_pos hzy,
    if_pos hzx, cross_contacts]
  omega

/-- Size, separation and target count at `2d+3`. -/
def AtThree (X : Finset (E d)) : Prop :=
  X.card = 2*d+3 ∧ Separated X ∧ contacts X = Values.twoDPlusThreeValue d

theorem AtThree.transport (h : AtThree X) (g : Congruent X Y) : AtThree Y :=
  ⟨g.card_eq.trans h.1,g.separated h.2.1,g.contacts_eq.trans h.2.2⟩

theorem core_square (hd : 1 ≤ d) : 2*d*(d-1) + d + d = 2*d^2 := by
  obtain ⟨a,rfl⟩ : ∃ a, d = a+1 := ⟨d-1,by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

theorem TripleModel.atThree {x y z : E d} (h : TripleModel l x y z) (hd : 6 ≤ d) :
    AtThree (triple x y z) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hsq := core_square hd1
  unfold AtThree
  rw [Values.twoDPlusThreeValue,if_neg (by omega : d ≠ 5)]
  rcases h with ⟨_,ho,s,t,u,rfl,rfl,rfl,h1,h2,h3⟩ | ⟨ho,hl,e,s,t,he,hf,hs,ht,hh,rfl,rfl,rfl⟩
  · obtain ⟨a,b,c⟩ := triple_spec (cap_separated hd1 s) (cap_separated hd1 t)
      (cap_separated hd1 u) h1.ge (by rw [dist_comm]; exact h2) (by rw [dist_comm]; exact h3)
    refine ⟨a,b,?_⟩
    rw [c,if_pos h1,if_pos ho,cap_degree hd1,cap_degree hd1,cap_degree hd1]
    omega
  · have hw := floor_window (by omega) ho
    have hst : threshold d < hamming s t := by rw [hh]; push_cast; exact hl
    have h1 : 1 ≤ dist (cap s) (cap t) := (cap_sep_iff hd1 s t).mpr hst.le
    have h2 := no_cap_contact hd1 ho s t
    have h3 := hybrid_contact hd2 e s he
    have h4 := hybrid_contact hd2 e t hf
    rw [hs] at h3
    rw [ht] at h4
    obtain ⟨a,b,c⟩ := triple_spec (cap_separated hd1 s) (cap_separated hd1 t)
      (hybrid_separated hd2 hw e) h1 h3 h4
    refine ⟨a,b,?_⟩
    rw [c,if_neg h2,if_neg ho,cap_degree hd1,cap_degree hd1,hybrid_degree hd2 hw]
    omega

/-- Every index occurs. -/
theorem realize_triple (hd : 6 ≤ d) (hl : l ∈ tripleIndices d) :
    ∃ X : Finset (E d), HasTriple l X := by
  by_cases ho : Values.OddSquare d
  · rw [tripleIndices,if_pos ho,mem_singleton] at hl
    obtain ⟨s,t,u,h1,h2,h3⟩ := touching_masks ho
    exact ⟨_,_,_,_,Or.inl ⟨hl,ho,s,t,u,rfl,rfl,rfl,h1,by rw [dist_comm]; exact h2,
      by rw [dist_comm]; exact h3⟩,Congruent.refl _⟩
  · rw [tripleIndices,if_neg ho,mem_Ioc] at hl
    have h1 := (floor_window (by omega) ho).2
    have h2 := threshold_lt_half (show 1 ≤ d by omega)
    have h3 : 2 * ⌊threshold d⌋₊ < d := by
      have : (2 * ⌊threshold d⌋₊ : ℝ) < d := by linarith
      exact_mod_cast this
    obtain ⟨e,s,t,a,b,c,f,g⟩ := mask_pair (d := d) hl.2 (by omega)
    exact ⟨_,_,_,_,Or.inr ⟨ho,(index_iff (by omega) ho).mpr hl.1,e,s,t,a,b,c,f,g,rfl,rfl,rfl⟩,
      Congruent.refl _⟩

/-! ### One congruence class for each index -/

theorem triple_map (f : E d ≃ᵢ E d) (hf : (cross d).image f = cross d) (x y z : E d) :
    Congruent (triple x y z) (triple (f x) (f y) (f z)) := by
  refine ⟨f,?_⟩
  rw [triple,triple,completion,completion,image_insert,image_insert,image_insert,hf]

theorem hamming_of_contact (hd : 1 ≤ d) {s t u v : Finset (Fin d)}
    (h : dist (cap s) (cap t) = 1) (g : dist (cap u) (cap v) = 1) : hamming s t = hamming u v := by
  have h1 := (cap_contact_iff hd s t).mp h
  have h2 := (cap_contact_iff hd u v).mp g
  exact_mod_cast h1.symm.trans h2

theorem hamming_empty (s : Finset (Fin d)) : hamming ∅ s = s.card := by simp [hamming]

theorem three_caps_congruent (hd : 1 ≤ d) {s t u s' t' u' : Finset (Fin d)}
    (h1 : dist (cap s) (cap t) = 1) (h2 : dist (cap s) (cap u) = 1) (h3 : dist (cap t) (cap u) = 1)
    (g1 : dist (cap s') (cap t') = 1) (g2 : dist (cap s') (cap u') = 1)
    (g3 : dist (cap t') (cap u') = 1) :
    Congruent (triple (cap s) (cap t) (cap u)) (triple (cap s') (cap t') (cap u')) := by
  have norm : ∀ a b c : Finset (Fin d), dist (cap a) (cap b) = 1 → dist (cap a) (cap c) = 1 →
      dist (cap b) (cap c) = 1 → ∃ v w : Finset (Fin d), dist (cap ∅) (cap v) = 1 ∧
        dist (cap ∅) (cap w) = 1 ∧ dist (cap v) (cap w) = 1 ∧
        Congruent (triple (cap a) (cap b) (cap c)) (triple (cap ∅) (cap v) (cap w)) := by
    intro a b c e1 e2 e3
    let f := signed (Equiv.refl (Fin d)) a
    have ha : f (cap a) = cap ∅ := cap_to_positive a
    have hb : f (cap b) = cap ((a \ b) ∪ (b \ a)) := flip_cap a b
    have hc : f (cap c) = cap ((a \ c) ∪ (c \ a)) := flip_cap a c
    refine ⟨(a \ b) ∪ (b \ a),(a \ c) ∪ (c \ a),?_,?_,?_,?_⟩
    · rw [← ha,← hb,f.isometry.dist_eq]; exact e1
    · rw [← ha,← hc,f.isometry.dist_eq]; exact e2
    · rw [← hb,← hc,f.isometry.dist_eq]; exact e3
    · have := triple_map f (signed_cross _ _) (cap a) (cap b) (cap c)
      rwa [ha,hb,hc] at this
  obtain ⟨v,w,a1,a2,a3,a4⟩ := norm s t u h1 h2 h3
  obtain ⟨v',w',b1,b2,b3,b4⟩ := norm s' t' u' g1 g2 g3
  have c1 := hamming_of_contact hd a1 b1
  have c2 := hamming_of_contact hd a2 b2
  have c3 := hamming_of_contact hd a3 b3
  have c4 := (cap_contact_iff hd _ _).mp a1
  have c5 := (cap_contact_iff hd _ _).mp a2
  rw [hamming_empty,hamming_empty] at c1 c2
  rw [hamming_empty] at c4 c5
  have c6 := threshold_lt_half hd
  have c7 : v.card + w.card < d := by
    have : (v.card : ℝ) + w.card < d := by linarith
    exact_mod_cast this
  obtain ⟨p,hp1,hp2⟩ := permute_two c1.symm c2.symm c3.symm (by omega)
  have := triple_map _ (signed_cross p ∅) (cap ∅) (cap v) (cap w)
  rw [permute_cap (s := ∅) (t := ∅) p (by simp),permute_cap p hp1,permute_cap p hp2] at this
  exact a4.trans (this.trans b4.symm)

theorem triple_model_congruent (hd : 5 ≤ d) {x y z x' y' z' : E d} (h : TripleModel l x y z)
    (g : TripleModel l x' y' z') : Congruent (triple x y z) (triple x' y' z') := by
  rcases h with ⟨_,ho,s,t,u,rfl,rfl,rfl,h1,h2,h3⟩ | ⟨ho,hl,e,s,t,he,hf,hs,ht,hh,rfl,rfl,rfl⟩
  · rcases g with ⟨_,_,s',t',u',rfl,rfl,rfl,g1,g2,g3⟩ | ⟨ho',_⟩
    · exact three_caps_congruent (by omega) h1 h2 h3 g1 g2 g3
    · exact absurd ho ho'
  · rcases g with ⟨_,ho',_⟩ | ⟨_,_,e',s',t',he',hf',hs',ht',hh',rfl,rfl,rfl⟩
    · exact absurd ho' ho
    · obtain ⟨p,hp0,hp1,hp2⟩ := permute_pair he' hf' he hf (hs'.trans hs.symm)
        (ht'.trans ht.symm) (hh'.trans hh.symm)
      have := triple_map _ (signed_cross p ∅) (cap s) (cap t) (hybrid e ⌊threshold d⌋₊)
      rwa [permute_cap p hp1,permute_cap p hp2,permute_hybrid p hp0] at this

/-- The regular cross-polytope inside a maximizer is unique. -/
theorem triple_core_unique (hd : 6 ≤ d) (h : AtThree X) (f g : E d ≃ᵢ E d)
    (hf : (cross d).image f ⊆ X) (hg : (cross d).image g ⊆ X) :
    (cross d).image f = (cross d).image g := core_unique (by omega) h.2.1 h.1 f g hf hg

/-- Among three points of which the third touches the first two, only the first two can be at
distance greater than one. -/
theorem far_pair {p q r a b : E d} (ha : a = p ∨ a = q ∨ a = r) (hb : b = p ∨ b = q ∨ b = r)
    (h1 : dist r p = 1) (h2 : dist r q = 1) (h : 1 < dist a b ^ 2) : dist a b = dist p q := by
  have bad : ∀ x : ℝ, x = 0 ∨ x = 1 → ¬ 1 < x^2 := by
    rintro x (rfl | rfl) <;> norm_num
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact absurd h (bad _ (Or.inl (dist_self _)))
  · rfl
  · exact absurd h (bad _ (Or.inr (by rw [dist_comm]; exact h1)))
  · exact dist_comm _ _
  · exact absurd h (bad _ (Or.inl (dist_self _)))
  · exact absurd h (bad _ (Or.inr (by rw [dist_comm]; exact h2)))
  · exact absurd h (bad _ (Or.inr h1))
  · exact absurd h (bad _ (Or.inr h2))
  · exact absurd h (bad _ (Or.inl (dist_self _)))

/-- Different indices give different congruence classes. -/
theorem triple_index_unique (hd : 6 ≤ d) {k : ℕ} {x y z x' y' z' : E d}
    (h : TripleModel l x y z) (g : TripleModel k x' y' z')
    (hc : Congruent (triple x y z) (triple x' y' z')) : l = k := by
  have hd1 : 1 ≤ d := by omega
  have hY := g.atThree hd
  have h' := h
  have g' := g
  rcases h with ⟨h0,ho,_⟩ | ⟨ho,hl,e,s,t,he,hf,hs,ht,hh,rfl,rfl,rfl⟩
  · rcases g with ⟨g0,_⟩ | ⟨ho',_⟩
    · omega
    · exact absurd ho ho'
  rcases g with ⟨_,ho',_⟩ | ⟨_,hl',e',s',t',he',hf',hs',ht',hh',rfl,rfl,rfl⟩
  · exact absurd ho' ho
  obtain ⟨f,hfe⟩ := hc
  have hrefl : (cross d).image (IsometryEquiv.refl (E d)) = cross d := image_id
  have hin : ∀ u v w : E d, cross d ⊆ triple u v w := fun u v w =>
    (subset_insert _ _).trans ((subset_insert _ _).trans (subset_insert _ _))
  have hcore : (cross d).image f = cross d := by
    refine Eq.trans (triple_core_unique hd hY f (IsometryEquiv.refl (E d)) ?_ ?_) hrefl
    · rw [← hfe]
      exact image_mono (f := f) (hin _ _ _)
    · rw [hrefl]
      exact hin _ _ _
  have hout : ∀ w ∈ triple (cap s) (cap t) (hybrid e ⌊threshold d⌋₊), w ∉ cross d →
      f w = cap s' ∨ f w = cap t' ∨ f w = hybrid e' ⌊threshold d⌋₊ := by
    intro w hw hn
    have h1 : f w ∈ triple (cap s') (cap t') (hybrid e' ⌊threshold d⌋₊) := by
      rw [← hfe]
      exact mem_image_of_mem f hw
    have h2 : f w ∉ cross d := by
      rw [← hcore]
      intro hm
      obtain ⟨v,hv,he⟩ := mem_image.mp hm
      exact hn (f.injective he ▸ hv)
    simp only [triple,completion,mem_insert] at h1
    rcases h1 with h1 | h1 | h1 | h1
    · exact Or.inr (Or.inr h1)
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h1
    · exact absurd h1 h2
  have k1 := hout (cap s) (by simp [triple,completion]) (fresh (cap_separated hd1 s))
  have k2 := hout (cap t) (by simp [triple,completion]) (fresh (cap_separated hd1 t))
  have q1 := cap_distance hd1 s t
  have q2 := cap_distance hd1 s' t'
  have q3 := hybrid_contact (show 2 ≤ d by omega) e' s' he'
  have q4 := hybrid_contact (show 2 ≤ d by omega) e' t' hf'
  rw [hs'] at q3
  rw [ht'] at q4
  have q5 : 1 < dist (cap s) (cap t) ^ 2 := by
    rw [q1,hh,lt_div_iff₀ (threshold_pos hd1),one_mul]
    push_cast
    exact hl
  rw [← f.isometry.dist_eq] at q1 q5
  have q6 : dist (f (cap s)) (f (cap t)) = dist (cap s') (cap t') :=
    far_pair k1 k2 q3 q4 q5
  rw [q6,q2,div_left_inj' (threshold_pos hd1).ne',hh,hh'] at q1
  have : 2*k = 2*l := by exact_mod_cast q1
  omega

#print axioms realize_triple
#print axioms triple_model_congruent
#print axioms triple_index_unique

end ContactProofs.PaperA
