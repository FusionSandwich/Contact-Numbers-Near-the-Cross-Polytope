/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.ShortForm

/-! # Lemma `lm:strong`: one component carries all the large eigenvalues -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA.Tol

variable {ι : Type*} [Fintype ι] {d : ℕ} {δ : ℝ} {p : ι → E d}

/-- Pairs of points of `Y` that are not short. -/
def missing (δ : ℝ) (p : ι → E d) (Y : Finset ι) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ i ∈ Y ∧ j ∈ Y ∧ 1 + δ < dist (p i) (p j) ^ 2
  symm := ⟨fun i j h => ⟨h.1.symm,h.2.2.1,h.2.1,by rw [dist_comm]; exact h.2.2.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem far_zero {Y : Finset ι} {i j : ι} (hi : i ∈ Y) (hj : j ∈ Y)
    (h : ¬ (missing δ p Y).Adj i j) : far δ p i j = 0 := by
  by_cases hij : i = j
  · subst hij; exact far_diag i
  · unfold far
    rw [if_pos]
    by_contra hx
    exact h ⟨hij,hi,hj,not_le.mp hx⟩

/-- Restriction of a vector to a set of indices. -/
def cut (S : ι → Prop) (u : ι → ℝ) (i : ι) : ℝ := if S i then u i else 0

theorem nsq_cut (S : ι → Prop) (u : ι → ℝ) :
    nsq u = nsq (cut S u) + nsq (cut (fun i => ¬ S i) u) := by
  unfold nsq cut
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : S i <;> simp [h]

theorem form_cut {A : ι → ι → ℝ} (S : ι → Prop) (u : ι → ℝ)
    (h : ∀ i j, u i ≠ 0 → u j ≠ 0 → S i → ¬ S j → A i j = 0 ∧ A j i = 0) :
    qform A u = qform A (cut S u) + qform A (cut (fun i => ¬ S i) u) := by
  unfold qform cut
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hi : S i <;> by_cases hj : S j <;> simp [hi, hj]
  · by_cases h1 : u i = 0
    · exact Or.inr (Or.inl h1)
    by_cases h2 : u j = 0
    · exact Or.inr (Or.inr h2)
    exact Or.inl (h i j h1 h2 hi hj).1
  · by_cases h1 : u i = 0
    · exact Or.inr (Or.inl h1)
    by_cases h2 : u j = 0
    · exact Or.inr (Or.inr h2)
    exact Or.inl (h j i h2 h1 hj hi).2

/-- Two nonnegative vectors on sets without missing pairs between them cannot both have
a large form. -/
theorem second_small (h0 : 0 < δ) (hp : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j))
    (hn : 2 < Fintype.card ι) {v w : ι → ℝ} (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i)
    (hv0 : v ≠ 0) (hw0 : w ≠ 0) (hdis : ∀ i, v i * w i = 0)
    (hvw : ∀ i j, v i ≠ 0 → w j ≠ 0 → far δ p i j = 0)
    (h : (1 + 2*(Fintype.card ι)^2*δ) * nsq v < qform (far δ p) v) :
    qform (far δ p) w < (1 - Fintype.card ι * δ) * nsq w := by
  have hcs := sum_sq_le v
  obtain ⟨n,hnd⟩ : ∃ n : ℝ, n = Fintype.card ι := ⟨_,rfl⟩
  have hn' : (2:ℝ) < n := by rw [hnd]; exact_mod_cast hn
  rw [← hnd] at h hcs ⊢
  have spos : ∀ {x : ι → ℝ}, (∀ i, 0 ≤ x i) → x ≠ 0 → 0 < ∑ i, x i := fun {x} hx h0 => by
    refine lt_of_le_of_ne (sum_nonneg fun i _ => hx i) fun he => h0 ?_
    ext i
    exact (sum_eq_zero_iff_of_nonneg fun i _ => hx i).mp he.symm i (mem_univ i)
  have ha := spos hv hv0
  have hb := spos hw hw0
  simp only [abs_of_nonneg (hv _)] at hcs
  have hwsq : nsq w ≤ (∑ i, w i)^2 := sum_sq_le_sq_sum_of_nonneg fun i _ => hw i
  obtain ⟨a,had⟩ : ∃ a, a = ∑ i, v i := ⟨_,rfl⟩
  obtain ⟨b,hbd⟩ : ∃ b, b = ∑ i, w i := ⟨_,rfl⟩
  let x : ι → ℝ := fun i => b * v i - a * w i
  have hx : ∑ i, x i = 0 := by
    simp only [x, sum_sub_distrib, ← mul_sum]; rw [had, hbd]; ring
  rw [← had] at ha hcs
  rw [← hbd] at hb hwsq
  have h1 := form_sum_zero p hx
  have h2 : nsq x = b^2 * nsq v + a^2 * nsq w := by
    simp only [nsq, mul_sum, ← sum_add_distrib, x]
    refine sum_congr rfl fun i _ => ?_
    linear_combination -2*a*b*hdis i
  have h3 : b^2 * qform (far δ p) v + a^2 * qform (far δ p) w - 2*(a*b)*(a*b)*δ ≤ qform (exc p) x := by
    have h4 : 2*(a*b)*(a*b)*δ = ∑ i, ∑ j, a*b*δ*(v i * w j + w i * v j) := by
      have h5 : ∑ i, ∑ j, a*b*δ*(v i * w j + w i * v j) =
          a*b*δ*((∑ i, v i)*(∑ j, w j) + (∑ i, w i)*(∑ j, v j)) := by
        rw [sum_mul_sum, sum_mul_sum, ← sum_add_distrib, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_add_distrib, mul_sum]
      rw [h5, ← had, ← hbd]; ring
    rw [h4]
    simp only [qform, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    have k1 := mul_le_mul_of_nonneg_right (far_le (δ := δ) hp i j)
      (mul_nonneg (sq_nonneg b) (mul_nonneg (hv i) (hv j)))
    have k2 := mul_le_mul_of_nonneg_right (far_le (δ := δ) hp i j)
      (mul_nonneg (sq_nonneg a) (mul_nonneg (hw i) (hw j)))
    have cross : ∀ i j, exc p i j * (v i * w j) ≤ δ * (v i * w j) := by
      intro i j
      by_cases h5 : v i = 0
      · simp [h5]
      by_cases h6 : w j = 0
      · simp [h6]
      have := exc_le (p := p) h0.le i j
      rw [hvw i j h5 h6, zero_add] at this
      exact mul_le_mul_of_nonneg_right this (mul_nonneg (hv i) (hw j))
    have k3 := mul_le_mul_of_nonneg_left (cross i j) (mul_nonneg ha.le hb.le)
    have k4 := mul_le_mul_of_nonneg_left (cross j i) (mul_nonneg ha.le hb.le)
    rw [exc_symm j i] at k4
    simp only [x]
    linarith
  have h6 : b^2 * ((1 + 2*n^2*δ) * nsq v) < b^2 * qform (far δ p) v :=
    mul_lt_mul_of_pos_left h (by positivity)
  have h7 : b^2*(2*n*δ)*a^2 ≤ b^2*(2*n*δ)*(n*nsq v) :=
    mul_le_mul_of_nonneg_left hcs (by positivity)
  have h8 : a^2 * (n*δ*nsq w) ≤ a^2*(n*δ*b^2) := by gcongr
  have h9 : a^2 * qform (far δ p) w < a^2 * ((1 - n*δ) * nsq w) := by
    have h10 : 0 ≤ (a*b)^2*δ*(n-2) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  exact lt_of_mul_lt_mul_left h9 (sq_nonneg a)

/-- Lemma `lm:strong`. If the form exceeds the identity by a little, then there is a connected
component of the graph of missing pairs of `Y` which only a set of at least `|Y| - d - 1` indices
covers. -/
theorem strong_component (h0 : 0 < δ) (hp : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j))
    (hn : 2 < Fintype.card ι) (hnδ : Fintype.card ι * δ < 1) {Y : Finset ι}
    (h : ¬ Below (far δ p) Y (1 + 2*(Fintype.card ι)^2*δ)) :
    ∃ K : (missing δ p Y).ConnectedComponent, ∀ C : Finset ι,
      (∀ i j, (missing δ p Y).Adj i j → (missing δ p Y).connectedComponentMk i = K → i ∈ C ∨ j ∈ C) →
      Y.card ≤ C.card + (d + 1) := by
  let G := missing δ p Y
  let comp : ι → G.ConnectedComponent := G.connectedComponentMk
  have hfar := far_nonneg (δ := δ) hp
  -- no entries between components
  have hsplit : ∀ (K : G.ConnectedComponent) (u : ι → ℝ), (∀ i ∉ Y, u i = 0) →
      ∀ i j, u i ≠ 0 → u j ≠ 0 → comp i = K → ¬ comp j = K → far δ p i j = 0 ∧ far δ p j i = 0 := by
    intro K u hu i j hi hj h1 h2
    have hiY : i ∈ Y := by by_contra hx; exact hi (hu i hx)
    have hjY : j ∈ Y := by by_contra hx; exact hj (hu j hx)
    have h3 : far δ p i j = 0 := far_zero hiY hjY fun ha =>
      h2 ((SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj ha).symm.trans h1)
    exact ⟨h3,by rw [far_symm]; exact h3⟩
  unfold Below at h
  push_neg at h
  obtain ⟨u,hu,hbig⟩ := h
  let v : ι → ℝ := fun i => |u i|
  have hv : ∀ i ∉ Y, v i = 0 := fun i hi => by simp [v, hu i hi]
  have hvbig : (1 + 2*(Fintype.card ι)^2*δ) * nsq v < qform (far δ p) v := by
    rw [nsq_abs]
    exact hbig.trans_le (form_le_abs hfar u)
  -- one component is already large
  obtain ⟨K,hK⟩ : ∃ K : G.ConnectedComponent,
      (1 + 2*(Fintype.card ι)^2*δ) * nsq (cut (fun i => comp i = K) v) <
        qform (far δ p) (cut (fun i => comp i = K) v) := by
    by_contra! hx
    have e1 : nsq v = ∑ K : G.ConnectedComponent, nsq (cut (fun i => comp i = K) v) := by
      unfold nsq cut
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_eq_single_of_mem (comp i) (mem_univ _) (fun K _ hK => by rw [if_neg (Ne.symm hK)]; simp),
        if_pos rfl]
    have e2 : qform (far δ p) v = ∑ K : G.ConnectedComponent,
        qform (far δ p) (cut (fun i => comp i = K) v) := by
      symm
      unfold qform cut
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_eq_single_of_mem (comp i) (mem_univ _)
        (fun K _ hK => by rw [if_neg (Ne.symm hK)]; ring), if_pos rfl]
      by_cases hij : comp j = comp i
      · rw [if_pos hij]
      · rw [if_neg hij, mul_zero, mul_zero]
        by_cases h1 : v i = 0
        · rw [h1]; ring
        by_cases h2 : v j = 0
        · rw [h2]; ring
        rw [(hsplit _ v hv i j h1 h2 rfl hij).1, zero_mul]
    rw [e1, e2, mul_sum] at hvbig
    exact absurd hvbig (not_lt.mpr (sum_le_sum fun K _ => hx K))
  refine ⟨K,fun C hC => ?_⟩
  by_contra! hlt
  let L1 : (ι → ℝ) →ₗ[ℝ] E d := Fintype.linearCombination ℝ p
  let L2 : (ι → ℝ) →ₗ[ℝ] ℝ := Fintype.linearCombination ℝ (fun _ : ι => (1:ℝ))
  let L : (ι → ℝ) →ₗ[ℝ] (E d × ℝ) := L1.prod L2
  obtain ⟨W,hW,hker⟩ := exists_kernel Y L
  have hfr : Module.finrank ℝ (E d × ℝ) = d + 1 := by simp [E]
  rw [hfr] at hW
  obtain ⟨x,hxW,hx0,hxC⟩ := exists_vanish W C (by omega)
  obtain ⟨hxY,hxL⟩ := hker x hxW
  have hx1 : ∑ i, x i • p i = 0 := by
    have := congrArg Prod.fst hxL
    simpa [L, L1, L2, Fintype.linearCombination_apply] using this
  have hx2 : ∑ i, x i = 0 := by
    have := congrArg Prod.snd hxL
    simpa [L, L1, L2, Fintype.linearCombination_apply] using this
  have e1 : qform (exc p) x = nsq x := by
    have := form_excess p 0 x
    rw [hx2, mul_zero, zero_mul, sub_zero] at this
    simp only [sub_zero, hx1, norm_zero] at this
    linarith
  have e2 := (abs_le.mp (form_close h0.le (far_close h0.le hp) x)).2
  rw [e1] at e2
  -- the part on K contributes nothing
  have e3 := form_cut (A := far δ p) (fun i => comp i = K) x (hsplit K x hxY)
  have e4 : qform (far δ p) (cut (fun i => comp i = K) x) = 0 := by
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    unfold cut
    by_cases h1 : comp i = K
    · by_cases h2 : x i = 0
      · simp [h2]
      by_cases h3 : x j = 0
      · simp [h3]
      have hiY : i ∈ Y := by by_contra hx; exact h2 (hxY i hx)
      have hjY : j ∈ Y := by by_contra hx; exact h3 (hxY j hx)
      by_cases h4 : G.Adj i j
      · rcases hC i j h4 h1 with h5 | h5
        · exact absurd (hxC i h5) h2
        · exact absurd (hxC j h5) h3
      · rw [far_zero hiY hjY h4, zero_mul]
    · simp [h1]
  rw [e4, zero_add] at e3
  have e5 := nsq_cut (fun i => comp i = K) x
  set y := cut (fun i => ¬ comp i = K) x with hy
  have hxpos := nsq_pos hx0
  have hκ : 0 < 1 - Fintype.card ι * δ := by linarith
  by_cases hy0 : y = 0
  · rw [hy0] at e3
    have : qform (far δ p) (0 : ι → ℝ) = 0 := by simp [qform]
    nlinarith
  have hvK0 : cut (fun i => comp i = K) v ≠ 0 := fun he => by
    rw [he] at hK
    simp [qform, nsq] at hK
  have e6 := second_small (p := p) h0 hp hn (v := cut (fun i => comp i = K) v)
    (w := fun i => |y i|) (fun i => by unfold cut; split <;> simp [v]) (fun i => abs_nonneg _) hvK0
    (fun he => hy0 (by
      ext i
      have := congrFun he i
      simpa using this)) (fun i => by
      simp only [y, cut]
      by_cases h1 : comp i = K <;> simp [h1]) (fun i j h1 h2 => by
      have a1 : comp i = K := by
        by_contra hx; exact h1 (by simp [cut, hx])
      have a2 : ¬ comp j = K := fun hx => h2 (by simp [y, cut, hx])
      have a3 : v i ≠ 0 := fun hx => h1 (by simp [cut, hx])
      have a4 : x j ≠ 0 := fun hx => h2 (by simp [y, cut, hx])
      have hiY : i ∈ Y := by by_contra hx; exact a3 (hv i hx)
      have hjY : j ∈ Y := by by_contra hx; exact a4 (hxY j hx)
      exact far_zero hiY hjY fun ha =>
        a2 ((SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj ha).symm.trans a1)) hK
  rw [nsq_abs] at e6
  have e7 := form_le_abs hfar y
  have e8 := nsq_nonneg (cut (fun i => comp i = K) x)
  nlinarith

#print axioms strong_component

end ContactProofs.PaperA.Tol
