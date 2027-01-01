/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FourTable

/-! # Four additions: Theorems `th:dichotomy` and `th:allsecond` -/

open Classical Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {X : Finset (E d)}

/-- The equations of four mutually touching additions with one free entry each. -/
theorem exists_quad {J : Fin 4 → Jet d} (h1 : ∀ i, (J i).free.card = 1) (hs : ∀ i, (J i).Still)
    (hT : ∀ i j, i ≠ j → (J i).Meets (J j) ∧ (J i).Meets1 (J j)) :
    ∃ q : Speeds.Quad d, ∀ i, (J i).free = {q.e i} ∧ q.v i = (J i).v ∧ q.R i = (J i).R ∧ q.β i = (J i).a (q.e i) := by
  choose e he using fun i => card_eq_one.mp (h1 i)
  have h0 : ∀ i, ∀ k ∉ ({e i} : Finset (Fin d)), (J i).a k = 0 := fun i k hk => hs i k (he i ▸ hk)
  have hin : ∀ i, |(J i).v (e i)| < 1 := fun i => Jet.inside (by simp [he])
  have hr : ∀ i, (J i).R * (J i).r = (J i).v (e i) * (J i).a (e i) := fun i => by
    rw [(J i).rad1, Jet.dot_on' (h0 i), sum_singleton]
  refine ⟨⟨e,fun i => (J i).v,fun i => (J i).R,fun i => (J i).a (e i),fun i k hk => Jet.sign (by simpa [he] using hk),
    fun i => (abs_lt.mp (hin i)).1,fun i => (abs_lt.mp (hin i)).2,fun i => (J i).pos,?_,?_,?_⟩,
    fun i => ⟨he i,rfl,rfl,rfl⟩⟩
  · intro i
    rw [(J i).radius, he]; simp; ring
  · intro i j hij
    exact (hT i j hij).1
  · intro i j hij
    have h2 := (hT i j hij).2
    unfold Jet.Meets1 at h2
    rw [Jet.dot_on (h0 i), Jet.dot_on' (h0 j), sum_singleton, sum_singleton] at h2
    have ri : (J i).r = (J i).v (e i) * (J i).a (e i) / (J i).R := by
      rw [eq_div_iff (J i).pos.ne', mul_comm]; exact hr i
    have rj : (J j).r = (J j).v (e j) * (J j).a (e j) / (J j).R := by
      rw [eq_div_iff (J j).pos.ne', mul_comm]; exact hr j
    rw [ri, rj] at h2
    linear_combination h2

theorem quad_square {q : Speeds.Quad d} {i j : Fin 4} (hij : i ≠ j) (he : q.e i = q.e j) (hi : q.b i = 0)
    (hj : q.b j = 0) : ∃ s : ℕ, Odd s ∧ d = s^2 := by
  obtain ⟨h,h1⟩ := q.same_eq hij he
  have Ri : q.R i ^ 2 = d + q.b i ^ 2 := q.rad i
  have Rj : q.R j ^ 2 = d + q.b j ^ 2 := q.rad j
  rw [hi] at Ri h1
  rw [hj] at Rj h1
  have hR : q.R i = q.R j := (pow_left_inj₀ (q.pos i).le (q.pos j).le two_ne_zero).mp (Ri.trans Rj.symm)
  have h2 : 2 * q.R i = ((d + 1 - 2*h : ℤ):ℝ) := by push_cast; linarith
  have h3 : (d + 1 - 2*h : ℤ)^2 = 4*d := by
    have : ((d + 1 - 2*h : ℤ):ℝ)^2 = 4*d := by rw [← h2]; linarith
    exact_mod_cast this
  have h4 : Even (d + 1 - 2*h : ℤ) := by
    have : Even ((d + 1 - 2*h : ℤ)^2) := by rw [h3]; exact ⟨2*d,by ring⟩
    exact (Int.even_pow' two_ne_zero).mp this
  obtain ⟨n,hn⟩ := h4
  have h5 : (d:ℤ) = n^2 := by rw [hn] at h3; linarith
  refine ⟨n.natAbs,?_,?_⟩
  · rw [Int.natAbs_odd, ← Int.odd_pow' (n := 2) two_ne_zero, ← h5, Int.odd_iff]
    omega
  · zify; rw [sq_abs]; exact h5

/-- The equations `x²+y² = 2sxy` for three numbers. -/
theorem three_magnitudes {s x y z : ℝ} (hs : 1 < s) (h1 : x^2+y^2 = 2*s*(x*y)) (h2 : x^2+z^2 = 2*s*(x*z))
    (h3 : y^2+z^2 = 2*s*(y*z)) : x = 0 := by
  by_cases hyz : y = z
  · subst hyz
    have : y^2 = 0 := by nlinarith [sq_nonneg y]
    have : y = 0 := by simpa using this
    rw [this] at h1
    have : x^2 = 0 := by linarith
    simpa using this
  · have h4 : y + z = 2*s*x := mul_left_cancel₀ (sub_ne_zero.mpr hyz) (by linear_combination h1 - h2)
    have h5 : y*z = x^2 := by
      have : z = 2*s*x - y := by linarith
      rw [this]; linear_combination -h1
    rw [h5] at h3
    have h6 : (2*s+1)*(s-1)*x^2 = 0 := by
      have : y^2 + z^2 = (2*s*x)^2 - 2*x^2 := by rw [← h4, ← h5]; ring
      rw [this] at h3; linear_combination h3/2
    have h7 : (2*s+1)*(s-1) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
    simpa using (mul_eq_zero.mp h6).resolve_left h7

/-- Four mutually touching additions with one free entry each: second order. -/
theorem quad_second (hd : 8 ≤ d) {J : Fin 4 → Jet d} (h1 : ∀ i, (J i).free.card = 1) (hs : ∀ i, (J i).Still)
    (hs2 : ∀ i, (J i).Still2) (hT : ∀ i j, i ≠ j → (J i).Meets (J j) ∧ (J i).Meets1 (J j))
    (hT2 : ∀ i j, i ≠ j → (J i).Meets2 (J j)) : ∀ i, (J i).a = 0 := by
  obtain ⟨q,hq⟩ := exists_quad h1 hs hT
  by_contra! hne
  have hβ : ∃ i, q.β i ≠ 0 := by
    obtain ⟨i,hi⟩ := hne
    refine ⟨i,fun h0 => hi ?_⟩
    ext k
    by_cases hk : k = q.e i
    · rw [hk, ← (hq i).2.2.2]; exact h0
    · exact hs i k (by simpa [(hq i).1] using hk)
  have key : ∀ i j, i ≠ j → q.e i = q.e j → q.b i = 0 → q.b j = 0 →
      2 * (q.β i * q.β j) = q.β i ^ 2 / q.R i + q.β j ^ 2 / q.R j := by
    intro i j hij he hi hj
    have h2 := hT2 i j hij
    have a0 : ∀ i, ∀ k ∉ ({q.e i} : Finset (Fin d)), (J i).a k = 0 := fun i k hk => hs i k ((hq i).1 ▸ hk)
    have c0 : ∀ i, ∀ k ∉ ({q.e i} : Finset (Fin d)), (J i).c k = 0 := fun i k hk => hs2 i k ((hq i).1 ▸ hk)
    have v0 : ∀ i, q.b i = 0 → (J i).v (q.e i) = 0 := fun i h => by rw [← (hq i).2.1]; exact h
    have sq : ∀ i, q.b i = 0 → (J i).s = q.β i ^ 2 / q.R i := by
      intro i h
      have r1 : (J i).r = 0 := by
        have := (J i).rad1
        rw [Jet.dot_on' (a0 i), sum_singleton, v0 i h, zero_mul] at this
        exact (mul_eq_zero.mp this).resolve_left (J i).pos.ne'
      have r2 := (J i).rad2
      rw [Jet.dot_on' (c0 i), Jet.dot_on (a0 i), sum_singleton, sum_singleton, v0 i h, r1, ← (hq i).2.2.2,
        ← (hq i).2.2.1] at r2
      rw [eq_div_iff (q.pos i).ne']; linarith
    unfold Jet.Meets2 at h2
    rw [Jet.dot_on (c0 i), Jet.dot_on' (c0 j), Jet.dot_on (a0 i), sum_singleton, sum_singleton, sum_singleton,
      sq i hi, sq j hj, v0 i hi |> fun h => (he ▸ h : (J i).v (q.e j) = 0),
      v0 j hj |> fun h => (he.symm ▸ h : (J j).v (q.e i) = 0), ← (hq i).2.2.2,
      show (J j).a (q.e i) = q.β j by rw [he]; exact ((hq j).2.2.2).symm] at h2
    linarith
  rcases q.first_order hd hβ with h | ⟨i,j,hij,he,hi,hj,hββ,hne⟩
  · obtain ⟨i,hi⟩ := hβ
    obtain ⟨j,k,_,hj,hk,_,hjk,_⟩ := Speeds.Quad.others i
    have hR : ∀ x, q.R x ^ 2 = d := fun x => by
      have : q.R x ^ 2 = d + q.b x ^ 2 := q.rad x
      rw [this, (h x x).2]; ring
    have hR' : ∀ x y, q.R x = q.R y := fun x y =>
      (pow_left_inj₀ (q.pos x).le (q.pos y).le two_ne_zero).mp ((hR x).trans (hR y).symm)
    have h4 : ∀ x y, x ≠ y → q.β x ^ 2 + q.β y ^ 2 = 2 * q.R i * (q.β x * q.β y) := by
      intro x y hxy
      have := key x y hxy (h x y).1 (h x x).2 (h y y).2
      rw [hR' x i, hR' y i] at this
      have hp := (q.pos i).ne'
      field_simp at this
      linarith
    exact hi (three_magnitudes (by linarith [q.big hd i]) (h4 i j hj.symm) (h4 i k hk.symm) (h4 j k hjk))
  · have h2 := key i j hij he hi hj
    rw [← hββ] at h2
    have p : 0 < q.β i ^ 2 := by positivity
    have b1 : q.β i ^ 2 / q.R i < q.β i ^ 2 := div_lt_self p (by linarith [q.big hd i])
    have b2 : q.β i ^ 2 / q.R j < q.β i ^ 2 := div_lt_self p (by linarith [q.big hd j])
    nlinarith

theorem quad_first (hd : 8 ≤ d) (ho : ¬ ∃ s : ℕ, Odd s ∧ d = s^2) {J : Fin 4 → Jet d}
    (h1 : ∀ i, (J i).free.card = 1) (hs : ∀ i, (J i).Still)
    (hT : ∀ i j, i ≠ j → (J i).Meets (J j) ∧ (J i).Meets1 (J j)) : ∀ i, (J i).a = 0 := by
  obtain ⟨q,hq⟩ := exists_quad h1 hs hT
  by_contra! hne
  obtain ⟨i,hi⟩ := hne
  have hβ : ∃ i, q.β i ≠ 0 := by
    refine ⟨i,fun h0 => hi ?_⟩
    ext k
    by_cases hk : k = q.e i
    · rw [hk, ← (hq i).2.2.2]; exact h0
    · exact hs i k (by simpa [(hq i).1] using hk)
  rcases q.first_order hd hβ with h | ⟨i,j,hij,he,hi,hj,_,_⟩
  · exact ho (quad_square (i := 0) (j := 1) (by decide) (h 0 1).1 (h 0 0).2 (h 1 1).2)
  · exact ho (quad_square hij he hi hj)

/-- A point with one free entry that touches a cap. -/
theorem companion_a {J K : Jet d} (hJ : J.free.card = 1) (hs : J.Still) (hK : K.free.card = 0) (hKs : K.Still)
    (hm : J.Meets1 K) : J.a = 0 := by
  obtain ⟨e,he⟩ := card_eq_one.mp hJ
  have hK0 := card_eq_zero.mp hK
  exact Jet.one_a he hs (Jet.cap_a hK0 hKs) hm (by
    by_contra h; exact absurd (Jet.mem_free.mpr h) (by simp [hK0]))

theorem companion_c {J K : Jet d} (hJ : J.free.card = 1) (hs : J.Still) (hs2 : J.Still2) (hK : K.free.card = 0)
    (hKs : K.Still) (hKs2 : K.Still2) (hm : J.Meets1 K) (hm2 : J.Meets2 K) : J.c = 0 := by
  obtain ⟨e,he⟩ := card_eq_one.mp hJ
  have hK0 := card_eq_zero.mp hK
  exact Jet.one_c he hs2 (companion_a hJ hs hK hKs hm) (Jet.cap_a hK0 hKs) (Jet.cap_c hK0 hKs2) hm2 (by
    by_contra h; exact absurd (Jet.mem_free.mpr h) (by simp [hK0]))

theorem fin_four {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i, P i := by
  intro i; fin_cases i <;> assumption

/-- A maximal configuration with the core and four additions, normalized to contain the regular core. -/
theorem four_fixed (hd : 8 ≤ d) (hn : X.card = 2*d+4) (hX : Separated X) (hf : contacts X = fourValue d)
    (hc : cross d ⊆ X) {u w : E d → E d} (hu : Motion X u) (hu0 : ∀ z ∈ cross d, u z = 0)
    (h : (¬ ∃ s : ℕ, Odd s ∧ d = s^2) ∨ Bent X u w ∧ ∀ z ∈ cross d, w z = 0) : ∀ x ∈ X, u x = 0 := by
  obtain ⟨p,hp,hx,hm,hmono⟩ := four_label hn hc
  have hpX : ∀ i, p i ∈ X := fun i => (hm _).mpr (Or.inr ⟨i,rfl⟩)
  have ht := four_table hd hX hf hc hp hx hm hmono
  obtain ⟨J,hfree,hs,hT,hzero,hb⟩ := four_jets (by omega) hX hc hx hpX u w hu hu0
  suffices ha : ∀ i, (J i).a = 0 by
    intro x hx'
    rcases (hm x).mp hx' with h1 | ⟨i,rfl⟩
    · exact hu0 x h1
    · exact hzero i (ha i)
  have cap : ∀ i, d - degree (cross d) (p i) = 0 → (J i).a = 0 := fun i h =>
    Jet.cap_a (card_eq_zero.mp ((hfree i).trans h)) (hs i)
  rcases ht with ht | ⟨ho,ht | ⟨m0,m1,m2,m3,t30⟩ | ⟨m0,m1,m2,m3,t20,t30⟩ | ⟨m0,m1,m2,m3,t20,t30,t32⟩⟩
  · exact fun i => cap i (ht i)
  · have h1 : ∀ i, (J i).free.card = 1 := fun i => (hfree i).trans (ht.1 i)
    have h2 : ∀ i j, i ≠ j → (J i).Meets (J j) ∧ (J i).Meets1 (J j) := fun i j hij => hT i j (ht.2 i j hij)
    rcases h with h | ⟨h3,h4⟩
    · exact quad_first hd h h1 hs h2
    · obtain ⟨h5,h6⟩ := hb h3 h4
      exact quad_second hd h1 hs h5 h2 fun i j hij => h6 i j (ht.2 i j hij)
  · exact fin_four (cap 0 m0) (cap 1 m1) (cap 2 m2)
      (companion_a ((hfree 3).trans m3) (hs 3) ((hfree 0).trans m0) (hs 0) (hT 3 0 t30).2)
  · exact fin_four (cap 0 m0) (cap 1 m1)
      (companion_a ((hfree 2).trans m2) (hs 2) ((hfree 0).trans m0) (hs 0) (hT 2 0 t20).2)
      (companion_a ((hfree 3).trans m3) (hs 3) ((hfree 0).trans m0) (hs 0) (hT 3 0 t30).2)
  · have a2 := companion_a ((hfree 2).trans m2) (hs 2) ((hfree 0).trans m0) (hs 0) (hT 2 0 t20).2
    refine fin_four (cap 0 m0) (cap 1 m1) a2 ?_
    obtain ⟨e,he⟩ := card_eq_one.mp ((hfree 2).trans m2)
    obtain ⟨x,y,hxy,hxy'⟩ := card_eq_two.mp ((hfree 3).trans m3)
    have h0 := card_eq_zero.mp ((hfree 0).trans m0)
    rcases h with h | ⟨h3,h4⟩
    · exact Jet.two_first hd ho hxy h0 he hxy' (cap 0 m0) a2 (hs 3) (hT 3 0 t30).1 (hT 3 2 t32).1 (hT 2 0 t20).1
        (hT 3 0 t30).2 (hT 3 2 t32).2
    · obtain ⟨h5,h6⟩ := hb h3 h4
      exact Jet.two_second hd hxy h0 he hxy' (cap 0 m0) a2 (Jet.cap_c h0 (h5 0))
        (companion_c ((hfree 2).trans m2) (hs 2) (h5 2) ((hfree 0).trans m0) (hs 0) (h5 0) (hT 2 0 t20).2 (h6 2 0 t20))
        (hs 3) (h5 3) (hT 3 0 t30).1 (hT 3 2 t32).1 (hT 3 0 t30).2 (hT 3 2 t32).2 (h6 3 0 t30) (h6 3 2 t32)

theorem four_normal (hc : ContainsCross X) : ∃ Y, Congruent Y X ∧ cross d ⊆ Y := by
  obtain ⟨f,hf⟩ := hc
  refine ⟨X.image f.symm,⟨f,?_⟩,?_⟩
  · rw [image_image, show (f ∘ f.symm : E d → E d) = id from funext f.apply_symm_apply, image_id]
  · intro z hz
    exact mem_image.mpr ⟨f z,hf (mem_image_of_mem f hz),f.symm_apply_apply z⟩

/-- First assertion of Theorem `th:allsecond`: every separated set of `2d+4` points with the core and
the largest number of contacts is second-order rigid. -/
theorem four_second (hd : 8 ≤ d) (hn : X.card = 2*d+4) (hX : Separated X) (hc : ContainsCross X)
    (hf : contacts X = fourValue d) : SecondRigid X := by
  obtain ⟨Y,hY,hcY⟩ := four_normal hc
  refine SecondRigid.congruent (second_of_fixed (by omega) hcY fun u w h1 h2 h3 h4 => ?_) hY
  exact four_fixed hd (by rw [← hY.card_eq, hn]) (hY.symm.separated hX) (by rw [← hY.contacts_eq, hf]) hcY h1 h3
    (Or.inr ⟨h2,h4⟩)

/-- First assertion of Theorem `th:dichotomy`: such a set is infinitesimally rigid unless the
dimension is an odd square. -/
theorem four_rigid (hd : 8 ≤ d) (hs : ¬ ∃ s : ℕ, Odd s ∧ d = s^2) (hn : X.card = 2*d+4) (hX : Separated X)
    (hc : ContainsCross X) (hf : contacts X = fourValue d) : Rigid X := by
  obtain ⟨Y,hY,hcY⟩ := four_normal hc
  refine Rigid.congruent (rigid_of_fixed (by omega) hcY fun u h1 h3 => ?_) hY
  exact four_fixed (w := 0) hd (by rw [← hY.card_eq, hn]) (hY.symm.separated hX) (by rw [← hY.contacts_eq, hf]) hcY h1 h3
    (Or.inl hs)

#print axioms four_second
#print axioms four_rigid

end ContactProofs.PaperA
