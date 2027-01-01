/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.ShortSphere

/-! # Lemma `lm:sphere` (c), Lemma `lm:matching` and the passage from sphericity to the motif -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA.Tol

variable {ι : Type*} [Fintype ι] {d : ℕ} {δ : ℝ} {p : ι → E d} {Y : Finset ι}
  {A : ι → ι → ℝ}

theorem single_left {κ : Type*} [Fintype κ] [DecidableEq κ] (i : κ) (x : EuclideanSpace ℝ κ) :
    inner ℝ (EuclideanSpace.single i (1:ℝ)) x = x i := by
  simp [EuclideanSpace.inner_single_left]

/-- An orthonormal basis of the vectors supported on `Y` that starts in the given subspace. -/
theorem adapted_basis {q : ℕ} {c : ℝ} (h : Rich A Y q c) :
    ∃ (b : Y → ι → ℝ) (Q : Finset Y), Q.card = q ∧ (∀ k, ∀ i ∉ Y, b k i = 0) ∧
      (∀ k, nsq (b k) = 1) ∧ (∀ k ∈ Q, c ≤ qform A (b k)) ∧
      ∀ i ∈ Y, ∀ j ∈ Y, ∑ k, b k i * b k j = if i = j then 1 else 0 := by
  obtain ⟨W,hW,hWu⟩ := h
  let V := EuclideanSpace ℝ Y
  let R : (ι → ℝ) →ₗ[ℝ] V :=
    (WithLp.linearEquiv 2 ℝ (Y → ℝ)).symm.toLinearMap ∘ₗ LinearMap.funLeft ℝ ℝ (Subtype.val : Y → ι)
  have hR : ∀ u (i : Y), R u i = u i.val := fun u i => rfl
  let R' := R ∘ₗ W.subtype
  have hinj : Function.Injective R' := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    ext i
    by_cases hi : i ∈ Y
    · have := congrArg (fun v : V => v ⟨i,hi⟩) hu
      exact this
    · exact (hWu u.val u.property).1 i hi
  have hfin : Module.finrank ℝ (LinearMap.range R') = Module.finrank ℝ W :=
    LinearMap.finrank_range_of_inj hinj
  have hle : q ≤ Fintype.card Y := by
    have h1 := (LinearMap.range R').finrank_le
    have h2 : Module.finrank ℝ V = Fintype.card Y := finrank_euclideanSpace
    omega
  let w := stdOrthonormalBasis ℝ (LinearMap.range R')
  obtain ⟨f⟩ : Nonempty (Fin q ↪ Y) := Function.Embedding.nonempty_of_card_le (by simpa using hle)
  let g : Fin q → V := fun k => (w ⟨k,by rw [hfin]; omega⟩ : V)
  have hg : Orthonormal ℝ g := by
    have h1 : Orthonormal ℝ fun k => (w k : V) := w.orthonormal.comp_linearIsometry
      (LinearMap.range R').subtypeₗᵢ
    refine h1.comp (fun k : Fin q => (⟨k,by rw [hfin]; omega⟩ : Fin _)) fun a b hab => ?_
    exact Fin.ext (by simpa using hab)
  let v : Y → V := Function.extend f g 0
  have hv : ∀ k, v (f k) = g k := fun k => f.injective.extend_apply g 0 k
  have hvo : Orthonormal ℝ ((Set.range f).restrict v) := by
    let e : Fin q ≃ Set.range f := Equiv.ofInjective f f.injective
    have : (Set.range f).restrict v = g ∘ e.symm := by
      ext1 x
      obtain ⟨k,rfl⟩ := e.surjective x
      simp only [Function.comp, e.symm_apply_apply]
      exact hv k
    rw [this]
    exact hg.comp _ e.symm.injective
  obtain ⟨b,hb⟩ := hvo.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace])
  let B : Y → ι → ℝ := fun k i => if h : i ∈ Y then b k ⟨i,h⟩ else 0
  have hB : ∀ k (i : Y), B k i.val = b k i := fun k i => by simp [B]
  have hB0 : ∀ k, ∀ i ∉ Y, B k i = 0 := fun k i hi => by simp [B, hi]
  refine ⟨B,univ.image f,?_,hB0,?_,?_,?_⟩
  · rw [card_image_of_injective _ f.injective]; simp
  · intro k
    have h1 : nsq (B k) = ∑ i : Y, B k i.val ^ 2 := by
      unfold nsq
      rw [sum_coe_sort Y fun i => B k i ^ 2]
      exact (sum_subset (subset_univ _) fun i _ hi => by rw [hB0 k i hi]; simp).symm
    rw [h1]
    have h2 := b.orthonormal.1 k
    have h3 : ‖b k‖^2 = ∑ i : Y, b k i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp
    rw [h2, one_pow] at h3
    simp only [hB]
    exact h3.symm
  · intro k hk
    obtain ⟨a,_,rfl⟩ := mem_image.mp hk
    have h1 : b (f a) = g a := (hb _ ⟨a,rfl⟩).trans (hv a)
    obtain ⟨u,hu⟩ : ∃ u, R' u = g a := (w ⟨a,by rw [hfin]; omega⟩).property
    have h2 : B (f a) = u.val := by
      ext i
      by_cases hi : i ∈ Y
      · have h3 := hB (f a) ⟨i,hi⟩
        simp only at h3
        rw [h3, h1, ← hu]; rfl
      · rw [hB0 _ i hi, (hWu u.val u.property).1 i hi]
    have h4 : nsq (B (f a)) = 1 := by
      have h1 : nsq (B (f a)) = ∑ i : Y, B (f a) i.val ^ 2 := by
        unfold nsq
        rw [sum_coe_sort Y fun i => B (f a) i ^ 2]
        exact (sum_subset (subset_univ _) fun i _ hi => by rw [hB0 _ i hi]; simp).symm
      rw [h1]
      have h2 := b.orthonormal.1 (f a)
      have h3 : ‖b (f a)‖^2 = ∑ i : Y, b (f a) i ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp
      rw [h2, one_pow] at h3
      simp only [hB]
      exact h3.symm
    have h5 := (hWu u.val u.property).2
    rw [← h2, h4, mul_one] at h5
    exact h5
  · intro i hi j hj
    let ei : V := EuclideanSpace.single ⟨i,hi⟩ (1:ℝ)
    let ej : V := EuclideanSpace.single ⟨j,hj⟩ (1:ℝ)
    have h1 : ∑ k, ⟪ei, b k⟫ * ⟪b k, ej⟫ = ⟪ei, ej⟫ := b.sum_inner_mul_inner ei ej
    have e1 : ∀ x : V, ⟪ei, x⟫ = x ⟨i,hi⟩ := fun x => single_left _ x
    have e2 : ∀ x : V, ⟪x, ej⟫ = x ⟨j,hj⟩ := fun x => by
      rw [real_inner_comm]; exact single_left _ x
    simp only [e1, e2] at h1
    have h2 : ∀ k, B k i * B k j = b k ⟨i,hi⟩ * b k ⟨j,hj⟩ := fun k => by simp [B, hi, hj]
    rw [sum_congr rfl fun k _ => h2 k]
    refine h1.trans ?_
    by_cases hij : i = j <;> simp [ej, PiLp.single_apply, hij]

theorem sum_on {f : ι → ℝ} (h : ∀ i ∉ Y, f i = 0) : ∑ i, f i = ∑ i ∈ Y, f i :=
  (sum_subset (subset_univ _) fun i _ hi => h i hi).symm

theorem form_on {u : ι → ℝ} (h : ∀ i ∉ Y, u i = 0) :
    qform A u = ∑ i ∈ Y, ∑ j ∈ Y, A i j * (u i * u j) := by
  unfold qform
  rw [sum_on (Y := Y) fun i hi => by simp [h i hi]]
  exact sum_congr rfl fun i _ => sum_on fun j hj => by simp [h j hj]

/-- The trace in an orthonormal basis. -/
theorem trace_basis (hd : ∀ i, A i i = 0) {b : Y → ι → ℝ} (hb0 : ∀ k, ∀ i ∉ Y, b k i = 0)
    (hb : ∀ i ∈ Y, ∀ j ∈ Y, ∑ k, b k i * b k j = if i = j then 1 else 0) :
    ∑ k, qform A (b k) = 0 := by
  simp only [form_on (hb0 _)]
  rw [sum_comm]
  refine sum_eq_zero fun i hi => ?_
  rw [sum_comm]
  refine sum_eq_zero fun j hj => ?_
  rw [← mul_sum, hb i hi j hj]
  split
  · rename_i h; subst h; rw [hd, zero_mul]
  · rw [mul_zero]

/-- Lemma `lm:sphere` (c), for sets of any size. -/
theorem Rich.trace_bound {q : ℕ} {α γ : ℝ} (hA : ∀ i j, 0 ≤ A i j) (hd : ∀ i, A i i = 0)
    (h : Rich A Y q (1-γ)) (hb : Below A Y (1+α)) :
    q * (1-γ) ≤ (Y.card - q) * (1+α) := by
  obtain ⟨b,Q,hQ,hb0,hb1,hbQ,hbb⟩ := adapted_basis h
  have h1 := trace_basis hd hb0 hbb
  have h2 : ∀ k, -(1+α) ≤ qform A (b k) := fun k => by
    have h3 := neg_form_le_abs hA (b k)
    have h4 := hb (fun i => |b k i|) fun i hi => by simp [hb0 k i hi]
    rw [nsq_abs, hb1, mul_one] at h4
    linarith
  rw [← sum_add_sum_compl Q] at h1
  have h3 : (q:ℝ) * (1-γ) ≤ ∑ k ∈ Q, qform A (b k) := by
    calc _ = ∑ _k ∈ Q, (1-γ) := by rw [sum_const, hQ, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun k hk => hbQ k hk
  have h4 : -((Y.card - q : ℝ) * (1+α)) ≤ ∑ k ∈ Qᶜ, qform A (b k) := by
    have h5 : (Qᶜ.card : ℝ) = Y.card - q := by
      rw [card_compl, hQ, Fintype.card_coe, Nat.cast_sub]
      rw [← hQ]; simpa using card_le_univ Q
    calc _ = ∑ _k ∈ Qᶜ, -(1+α) := by rw [sum_const, nsmul_eq_mul, h5]; ring
      _ ≤ _ := sum_le_sum fun k _ => h2 k
  linarith

/-- Rows applied to a vector. -/
def app (A : ι → ι → ℝ) (Y : Finset ι) (u : ι → ℝ) (i : ι) : ℝ := ∑ j ∈ Y, A i j * u j

/-- The norm bound that follows from the bound of the form. -/
theorem app_bound (hA : ∀ i j, 0 ≤ A i j) (hs : ∀ i j, A i j = A j i) {c : ℝ} (hc : 0 < c)
    (hb : Below A Y c) {u : ι → ℝ} (hu : ∀ i ∉ Y, u i = 0) :
    ∑ i ∈ Y, app A Y u i ^ 2 ≤ c^2 * nsq u := by
  let v : ι → ℝ := fun i => if i ∈ Y then app A Y u i / c else 0
  have hv : ∀ i ∉ Y, v i = 0 := fun i hi => by simp [v, hi]
  have h1 := hb (u + v) fun i hi => by simp [hu i hi, hv i hi]
  have h2 : -qform A (u - v) ≤ c * nsq (u - v) := by
    refine (neg_form_le_abs hA _).trans ?_
    have := hb (fun i => |(u - v) i|) fun i hi => by simp [hu i hi, hv i hi]
    rwa [nsq_abs] at this
  have h3 : nsq (u + v) + nsq (u - v) = 2 * nsq u + 2 * nsq v := by
    simp only [nsq, mul_sum, ← sum_add_distrib, Pi.add_apply, Pi.sub_apply]
    exact sum_congr rfl fun i _ => by ring
  have h4 : qform A (u + v) - qform A (u - v) = 4 * ∑ i ∈ Y, v i * app A Y u i := by
    rw [form_on (Y := Y) (fun i hi => by simp [hu i hi, hv i hi]),
      form_on (Y := Y) (fun i hi => by simp [hu i hi, hv i hi])]
    have e1 : ∑ i ∈ Y, v i * app A Y u i = ∑ i ∈ Y, ∑ j ∈ Y, A i j * (v i * u j) := by
      refine sum_congr rfl fun i _ => ?_
      rw [app, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    have e2 : ∑ i ∈ Y, v i * app A Y u i = ∑ i ∈ Y, ∑ j ∈ Y, A i j * (u i * v j) := by
      rw [e1, sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [hs]; ring
    have e3 : 4 * ∑ i ∈ Y, v i * app A Y u i = 2 * (∑ i ∈ Y, ∑ j ∈ Y, A i j * (v i * u j)) +
        2 * ∑ i ∈ Y, ∑ j ∈ Y, A i j * (u i * v j) := by rw [← e1, ← e2]; ring
    rw [e3, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  have h5 : ∑ i ∈ Y, v i * app A Y u i = (∑ i ∈ Y, app A Y u i ^ 2) / c := by
    rw [sum_div]
    refine sum_congr rfl fun i hi => ?_
    simp only [v, if_pos hi]; ring
  have h6 : nsq v = (∑ i ∈ Y, app A Y u i ^ 2) / c^2 := by
    rw [nsq, sum_on (Y := Y) (fun i hi => by simp [hv i hi]), sum_div]
    refine sum_congr rfl fun i hi => ?_
    simp only [v, if_pos hi]; ring
  rw [h5] at h4
  rw [h6] at h3
  set F := ∑ i ∈ Y, app A Y u i ^ 2
  have h7 : 4 * (F/c) ≤ c * (2 * nsq u + 2 * (F/c^2)) := by
    rw [← h3, ← h4]; linarith
  have h8 : c * (2 * (F/c^2)) = 2 * (F/c) := by field_simp
  have h9 : F/c ≤ c * nsq u := by linarith
  rw [div_le_iff₀ hc] at h9
  linarith

/-- The squared matrix in the last step before the motif. -/
def sqr (A : ι → ι → ℝ) (Y : Finset ι) (i j : ι) : ℝ := ∑ k ∈ Y, A i k * A k j

theorem near_involution {γ : ℝ} (hA : ∀ i j, 0 ≤ A i j) (hs : ∀ i j, A i j = A j i)
    (hdiag : ∀ i, A i i = 0) (hY : Y.card = 2*d) (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1)
    (hb : Below A Y (1+γ)) (hr : Rich A Y d (1-γ)) :
    (∀ i ∈ Y, 1 - 8*(d*γ) ≤ sqr A Y i i) ∧ ∀ i ∈ Y, ∀ j ∈ Y, i ≠ j → sqr A Y i j ≤ 4*(d*γ) := by
  obtain ⟨b,Q,hQ,hb0,hb1,hbQ,hbb⟩ := adapted_basis hr
  have hc : 0 < 1 + γ := by linarith
  let r : ι → ℝ := fun i => sqr A Y i i
  -- the Frobenius norm in the basis
  have h1 : ∑ k, ∑ i ∈ Y, app A Y (b k) i ^ 2 = ∑ i ∈ Y, r i := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    have h2 : ∀ k, app A Y (b k) i ^ 2 = ∑ j ∈ Y, ∑ l ∈ Y, A i j * A i l * (b k j * b k l) := by
      intro k
      rw [app, sq, sum_mul_sum]
      exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => by ring
    simp only [h2]
    rw [sum_comm]
    simp only [r, sqr]
    refine sum_congr rfl fun j hj => ?_
    rw [sum_comm]
    have h3 : ∀ l ∈ Y, ∑ k, A i j * A i l * (b k j * b k l) = if j = l then A i j * A i l else 0 := by
      intro l hl
      rw [← mul_sum, hbb j hj l hl]; split <;> ring
    rw [sum_congr rfl h3, sum_ite_eq, if_pos hj, hs j i]
  have h2 : ∀ k, qform A (b k) ^ 2 ≤ ∑ i ∈ Y, app A Y (b k) i ^ 2 := by
    intro k
    have h3 : qform A (b k) = ∑ i ∈ Y, b k i * app A Y (b k) i := by
      rw [form_on (hb0 k)]
      refine sum_congr rfl fun i _ => ?_
      rw [app, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [h3]
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    have h4 : ∑ i ∈ Y, b k i ^ 2 = 1 := by
      rw [← hb1 k, nsq, sum_on (Y := Y) fun i hi => by simp [hb0 k i hi]]
    rw [h4, one_mul]
  have htr := trace_basis hdiag hb0 hbb
  rw [← sum_add_sum_compl Q] at htr
  have hQc : Qᶜ.card = d := by
    rw [card_compl, hQ, Fintype.card_coe, hY]; omega
  have a1 : (d:ℝ) * (1-γ) ≤ ∑ k ∈ Q, qform A (b k) := by
    calc _ = ∑ _k ∈ Q, (1-γ) := by rw [sum_const, hQ, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun k hk => hbQ k hk
  have a2 : (d:ℝ) * (1-γ)^2 ≤ ∑ k ∈ Q, qform A (b k) ^ 2 := by
    calc _ = ∑ _k ∈ Q, (1-γ)^2 := by rw [sum_const, hQ, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun k hk => pow_le_pow_left₀ (by linarith) (hbQ k hk) 2
  have a3 : (d:ℝ) * (1-γ)^2 ≤ ∑ k ∈ Qᶜ, qform A (b k) ^ 2 := by
    by_cases hd0 : d = 0
    · subst hd0; simp; exact sum_nonneg fun _ _ => sq_nonneg _
    have hdp : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd0
    have h3 := sq_sum_le_card_mul_sum_sq (s := Qᶜ) (f := fun k => qform A (b k))
    rw [hQc] at h3
    have h4 : (d * (1-γ))^2 ≤ (∑ k ∈ Qᶜ, qform A (b k))^2 := by
      have h5 : ∑ k ∈ Qᶜ, qform A (b k) = -∑ k ∈ Q, qform A (b k) := by linarith
      rw [h5, neg_sq]
      exact pow_le_pow_left₀ (mul_nonneg hdp.le (by linarith)) a1 2
    have h6 := h4.trans h3
    have h7 : (d:ℝ) * (d * (1-γ)^2) ≤ d * ∑ k ∈ Qᶜ, qform A (b k) ^ 2 := by linarith
    exact le_of_mul_le_mul_left h7 hdp
  have hF : 2*d*(1-γ)^2 ≤ ∑ i ∈ Y, r i := by
    rw [← h1]
    refine le_trans ?_ (sum_le_sum fun k _ => h2 k)
    rw [← sum_add_sum_compl Q]
    linarith
  -- rows and columns
  have hrow : ∀ i ∈ Y, r i ≤ (1+γ)^2 := by
    intro i hi
    have h3 := app_bound (Y := Y) hA hs hc hb (u := Pi.single i 1) fun k hk => by
      have : k ≠ i := fun he => hk (he ▸ hi)
      simp [Pi.single_apply, this]
    have h4 : nsq (Pi.single i (1:ℝ)) = 1 := by simp [nsq, Pi.single_apply]
    have h5 : ∀ a, app A Y (Pi.single i 1) a = A a i := by
      intro a; simp [app, Pi.single_apply, hi]
    rw [h4, mul_one] at h3
    simp only [h5] at h3
    have h6 : r i = ∑ a ∈ Y, A a i ^ 2 := by
      simp only [r, sqr]
      exact sum_congr rfl fun a _ => by rw [hs i a]; ring
    rw [h6]; exact h3
  have hsum : ∑ i ∈ Y, ((1+γ)^2 - r i) ≤ 8*(d*γ) := by
    rw [sum_sub_distrib, sum_const, hY, nsmul_eq_mul]
    push_cast
    nlinarith
  have hone : ∀ i ∈ Y, (1+γ)^2 - r i ≤ 8*(d*γ) := fun i hi =>
    (single_le_sum (f := fun i => (1+γ)^2 - r i) (fun j hj => sub_nonneg.mpr (hrow j hj)) hi).trans hsum
  refine ⟨fun i hi => ?_,fun i hi j hj hij => ?_⟩
  · have := hone i hi
    simp only [r] at this
    nlinarith
  · have h3 := app_bound (Y := Y) hA hs hc hb (u := Pi.single i 1 + Pi.single j 1) fun k hk => by
      have h4 : k ≠ i := fun he => hk (he ▸ hi)
      have h5 : k ≠ j := fun he => hk (he ▸ hj)
      simp [Pi.single_apply, h4, h5]
    have h4 : nsq (Pi.single i (1:ℝ) + Pi.single j 1) = 2 := by
      have : ∀ k, (Pi.single i (1:ℝ) + Pi.single j 1 : ι → ℝ) k ^ 2 =
          (if k = i then 1 else 0) + (if k = j then 1 else 0) := by
        intro k
        by_cases h5 : k = i
        · simp [Pi.single_apply, h5, hij]
        · by_cases h6 : k = j
          · simp [Pi.single_apply, h6, Ne.symm hij]
          · simp [Pi.single_apply, h5, h6]
      simp only [nsq, this, sum_add_distrib, Fintype.sum_ite_eq']
      norm_num
    have h5 : ∀ a, app A Y (Pi.single i 1 + Pi.single j 1) a = A a i + A a j := by
      intro a
      simp [app, Pi.single_apply, mul_add, sum_add_distrib, hi, hj]
    rw [h4] at h3
    simp only [h5] at h3
    have h6 : ∑ a ∈ Y, (A a i + A a j)^2 = r i + r j + 2 * sqr A Y i j := by
      simp only [r, sqr, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun a _ => by rw [hs i a, hs j a]; ring
    rw [h6] at h3
    have h7 : ((1+γ)^2 - r i) + ((1+γ)^2 - r j) ≤ 8*(d*γ) := by
      refine le_trans ?_ hsum
      rw [← sum_pair hij (f := fun i => (1+γ)^2 - r i)]
      exact sum_le_sum_of_subset_of_nonneg (by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact hi
        · rw [mem_singleton.mp hx]; exact hj) fun k hk _ => sub_nonneg.mpr (hrow k hk)
    linarith

#print axioms Rich.trace_bound
#print axioms near_involution

end ContactProofs.PaperA.Tol
