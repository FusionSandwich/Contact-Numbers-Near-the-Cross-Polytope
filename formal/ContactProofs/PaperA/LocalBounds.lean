/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.SmallRates

/-! # Explicit local estimates (Lemma `lem:localbounds`) and alignment -/

open Classical Finset Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

section Abstract
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The linear local estimate. -/
theorem local_linear {D q : W} {β B ρ : ℝ} (hB : 0 < B) (h0 : 0 ≤ ρ) (hq : ‖q‖ ≤ B * ρ^2)
    (hD : β * ρ ≤ ‖D‖) (hr : ρ ≤ β / (2*B)) : β * ρ / 2 ≤ ‖D + q‖ := by
  have h1 : ‖D‖ ≤ ‖D + q‖ + ‖q‖ := by
    have := norm_sub_le (D + q) q
    rwa [add_sub_cancel_right] at this
  rw [le_div_iff₀ (by positivity)] at hr
  nlinarith [mul_le_mul_of_nonneg_right hr h0]

/-- The quadratic local estimate. The condition on `κ` says that `Q(u)` has distance at least
`κ‖u‖²` from the image of `D`. -/
theorem local_quadratic (D : V →ₗ[ℝ] W) (P : V →ₗ[ℝ] V →ₗ[ℝ] W) (hsym : ∀ x y, P x y = P y x)
    (S K : Submodule ℝ V) (hKS : K ≤ S) (hKD : ∀ u ∈ K, D u = 0) {β κ B : ℝ} (hβ : 0 < β) (hκ : 0 < κ)
    (hκB : κ ≤ B) (hP : ∀ x ∈ S, ∀ y ∈ S, ‖P x y‖ ≤ B * ‖x‖ * ‖y‖)
    (hD : ∀ w ∈ S, w ∈ Kᗮ → β * ‖w‖ ≤ ‖D w‖)
    (hQ : ∀ u ∈ K, ∀ w, κ * ‖u‖^2 ≤ ‖P u u + D w‖)
    {z : V} (hz : z ∈ S) (hr : ‖z‖ ≤ κ * β / (16 * B^2)) : κ * ‖z‖^2 / 2 ≤ ‖D z + P z z‖ := by
  have hB : 0 < B := hκ.trans_le hκB
  by_contra! h
  obtain ⟨u,hu,w,hw,rfl⟩ := K.exists_add_mem_mem_orthogonal z
  have hwS : w ∈ S := by
    have := S.sub_mem hz (hKS hu)
    rwa [add_sub_cancel_left] at this
  have hsq : ‖u + w‖^2 = ‖u‖^2 + ‖w‖^2 := by
    rw [norm_add_sq_real, (Submodule.mem_orthogonal _ _).mp hw u hu]; ring
  set ρ := ‖u + w‖ with hρ
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  have hu0 := norm_nonneg u
  have hw0 := norm_nonneg w
  have hupos : ‖u‖ ≤ ρ := by
    refine le_of_sq_le_sq ?_ hρ0
    nlinarith [sq_nonneg ‖w‖]
  have hρpos : 0 < ρ := by
    rcases hρ0.lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1] at h
      have := norm_nonneg (D (u+w) + P (u+w) (u+w))
      linarith
  rw [le_div_iff₀ (by positivity)] at hr
  have h1 : β * ‖w‖ ≤ 2 * B * ρ^2 := by
    refine (hD w hwS hw).trans ?_
    have e : D w = (D (u+w) + P (u+w) (u+w)) - P (u+w) (u+w) := by rw [map_add, hKD u hu]; abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have h2 := hP _ hz _ hz
    have h3 := mul_le_mul_of_nonneg_right hκB (sq_nonneg ρ)
    nlinarith [sq_nonneg ρ]
  have h2 : 8 * B * ‖w‖ ≤ κ * ρ := by
    have h3 : β * (8 * B * ‖w‖) ≤ β * (κ * ρ) := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 8 * B)
      have h4 := mul_le_mul_of_nonneg_right hr hρ0
      nlinarith
    exact le_of_mul_le_mul_left h3 hβ
  have h3 : κ * ‖u‖^2 ≤ ‖D (u+w) + P (u+w) (u+w)‖ + 2 * B * ρ * ‖w‖ := by
    refine (hQ u hu w).trans ?_
    have e : P u u + D w = (D (u+w) + P (u+w) (u+w)) - P (u + w + u) w := by
      simp only [map_add, LinearMap.add_apply, hKD u hu, hsym w u]; abel
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
    refine (hP _ (S.add_mem hz (hKS hu)) _ hwS).trans ?_
    have h4 : ‖u + w + u‖ ≤ 2 * ρ := (norm_add_le _ _).trans (by linarith)
    have := mul_le_mul_of_nonneg_left h4 hB.le
    nlinarith [mul_le_mul_of_nonneg_right this hw0]
  have h5 : κ * (κ * ρ) ≤ B * (κ * ρ) := mul_le_mul_of_nonneg_right hκB (by positivity)
  have h6 : 8 * ‖w‖ ≤ ρ := by
    have : B * (8 * ‖w‖) ≤ B * ρ := by nlinarith
    exact le_of_mul_le_mul_left this hB
  have h7 : 64 * ‖w‖^2 ≤ ρ^2 := by nlinarith
  have h8 := mul_le_mul_of_nonneg_left h7 hκ.le
  have h9 := mul_le_mul_of_nonneg_right h2 hρ0
  have h10 : 0 < κ * ρ^2 := by positivity
  nlinarith

end Abstract

variable {d n : ℕ}

/-- Velocities with the Euclidean norm. -/
abbrev Vel (d n : ℕ) := PiLp 2 fun _ : Fin n => E d

abbrev Edge (n : ℕ) := EuclideanSpace ℝ (Fin n × Fin n)

/-- The polarized quadratic term on the pairs in `T`. -/
def edgeForm (T : Finset (Fin n × Fin n)) : Vel d n →ₗ[ℝ] Vel d n →ₗ[ℝ] Edge n :=
  LinearMap.mk₂ ℝ (fun x y => WithLp.toLp 2 fun a => if a ∈ T then ⟪x a.1 - x a.2, y a.1 - y a.2⟫ else 0)
    (by
      intro x x' y; ext a
      simp only [PiLp.add_apply]
      split_ifs
      · rw [← inner_add_left]; congr 1; abel
      · simp)
    (by
      intro c x y; ext a
      simp only [PiLp.smul_apply, smul_eq_mul]
      split_ifs
      · rw [← smul_sub, real_inner_smul_left]
      · simp)
    (by
      intro x y y'; ext a
      simp only [PiLp.add_apply]
      split_ifs
      · rw [← inner_add_right]; congr 1; abel
      · simp)
    (by
      intro c x y; ext a
      simp only [PiLp.smul_apply, smul_eq_mul]
      split_ifs
      · rw [← smul_sub, real_inner_smul_right]
      · simp)

theorem edgeForm_apply (T : Finset (Fin n × Fin n)) (x y : Vel d n) (a : Fin n × Fin n) :
    edgeForm T x y a = if a ∈ T then ⟪x a.1 - x a.2, y a.1 - y a.2⟫ else 0 := rfl

/-- The derivative of the squared lengths of the contacts. -/
def edgeMap (p : Fin n → E d) : Vel d n →ₗ[ℝ] Edge n := (2:ℝ) • edgeForm (pairsL 0 p) (WithLp.toLp 2 p)

theorem edgeMap_apply (p : Fin n → E d) (y : Vel d n) (a : Fin n × Fin n) :
    edgeMap p y a = if a ∈ pairsL 0 p then 2 * ⟪p a.1 - p a.2, y a.1 - y a.2⟫ else 0 := by
  change 2 * (if a ∈ pairsL 0 p then _ else (0:ℝ)) = _
  split_ifs <;> simp

/-- Trivial velocities. -/
def trivialSpace (p : Fin n → E d) : Submodule ℝ (Vel d n) where
  carrier := {v | TrivialL p v.ofLp}
  zero_mem' := ⟨0,0,by simp,by simp⟩
  add_mem' := by
    rintro x y ⟨b,W,h1,h2⟩ ⟨b',W',h3,h4⟩
    refine ⟨b+b',W+W',fun x => by rw [LinearMap.add_apply, inner_add_left, h1, h3, add_zero],fun i => ?_⟩
    change x i + y i = _
    rw [h2 i, h4 i, LinearMap.add_apply]; abel
  smul_mem' := by
    rintro c x ⟨b,W,h1,h2⟩
    refine ⟨c•b,c•W,fun x => by rw [LinearMap.smul_apply, inner_smul_left, h1, mul_zero],fun i => ?_⟩
    change c • x i = _
    rw [h2 i, LinearMap.smul_apply, smul_add]

theorem mem_trivialSpace {p : Fin n → E d} {v : Vel d n} : v ∈ trivialSpace p ↔ TrivialL p v.ofLp := Iff.rfl

/-- The displacements that remain after least-squares alignment. -/
def aligned (p : Fin n → E d) : Submodule ℝ (Vel d n) := (trivialSpace p)ᗮ

theorem aligned_sum {p : Fin n → E d} {z : Vel d n} (hz : z ∈ aligned p) : ∑ i, z i = 0 := by
  refine ext_inner_left ℝ fun b => ?_
  have h := (Submodule.mem_orthogonal _ _).mp hz (WithLp.toLp 2 fun _ => b) ⟨b,0,by simp,by simp⟩
  rw [PiLp.inner_apply] at h
  rw [inner_sum, inner_zero_right]; exact h

/-- Sum of the squared differences over the increasing pairs of a centred family. -/
theorem spread_sum {z : Vel d n} (hz : ∑ i, z i = 0) (T : Finset (Fin n × Fin n)) (hT : ∀ a ∈ T, a.1 < a.2) :
    ∑ a ∈ T, ‖z a.1 - z a.2‖^2 ≤ n * ‖z‖^2 := by
  have h1 : ∑ a : Fin n × Fin n, ‖z a.1 - z a.2‖^2 = 2 * (n * ‖z‖^2) := by
    rw [Fintype.sum_prod_type]
    have : ∀ i j, ‖z i - z j‖^2 = ‖z i‖^2 - 2 * ⟪z i, z j⟫ + ‖z j‖^2 := fun i j => norm_sub_sq_real _ _
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← inner_sum, hz, inner_zero_right, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [PiLp.norm_sq_eq_of_L2]; ring
  have h2 : ∑ a ∈ T, ‖z a.1 - z a.2‖^2 + ∑ a ∈ T.image Prod.swap, ‖z a.1 - z a.2‖^2 ≤
      ∑ a : Fin n × Fin n, ‖z a.1 - z a.2‖^2 := by
    rw [← sum_union]
    · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    · rw [disjoint_left]
      rintro a h h'
      obtain ⟨b,hb,rfl⟩ := mem_image.mp h'
      exact (hT _ h).not_gt (hT _ hb)
  rw [sum_image fun a _ b _ h => Prod.swap_injective h] at h2
  simp only [Prod.fst_swap, Prod.snd_swap] at h2
  have h3 : ∑ a ∈ T, ‖z a.2 - z a.1‖^2 = ∑ a ∈ T, ‖z a.1 - z a.2‖^2 :=
    sum_congr rfl fun a _ => by rw [norm_sub_rev (z a.2) (z a.1)]
  rw [h3, h1] at h2
  linarith

theorem pair_bound (z : Vel d n) {i j : Fin n} (hij : i ≠ j) : ‖z i - z j‖^2 ≤ 2 * ‖z‖^2 := by
  have h1 : ‖z i‖^2 + ‖z j‖^2 ≤ ‖z‖^2 := by
    have e : ‖z‖^2 = ∑ i, ‖z i‖^2 := PiLp.norm_sq_eq_of_L2 _ z
    rw [e, ← sum_pair (f := fun i => ‖z i‖^2) hij]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have h2 := norm_sub_sq_real (z i) (z j)
  have h3 := norm_add_sq_real (z i) (z j)
  nlinarith [sq_nonneg ‖z i + z j‖]

/-- The bilinear form has norm at most `√(2n)` on centred fields. -/
theorem edgeForm_bound {T : Finset (Fin n × Fin n)} (hT : ∀ a ∈ T, a.1 < a.2) {x y : Vel d n}
    (hy : ∑ i, y i = 0) : ‖edgeForm T x y‖ ≤ Real.sqrt (2*n) * ‖x‖ * ‖y‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), EuclideanSpace.real_norm_sq_eq]
  have h1 : ∑ a, edgeForm T x y a ^ 2 = ∑ a ∈ T, ⟪x a.1 - x a.2, y a.1 - y a.2⟫^2 := by
    rw [← sum_filter_add_sum_filter_not univ (· ∈ T), sum_eq_zero (s := univ.filter (· ∉ T)), add_zero]
    · refine sum_congr (by ext; simp) fun a ha => ?_
      rw [edgeForm_apply, if_pos ha]
    · intro a ha
      rw [edgeForm_apply, if_neg (mem_filter.mp ha).2]; ring
  rw [h1]
  calc _ ≤ ∑ a ∈ T, 2 * ‖x‖^2 * ‖y a.1 - y a.2‖^2 := by
        refine sum_le_sum fun a ha => ?_
        have h2 := pair_bound x (hT a ha).ne
        have h3 := abs_real_inner_le_norm (x a.1 - x a.2) (y a.1 - y a.2)
        have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
        rw [sq_abs, mul_pow] at h4
        exact h4.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
    _ ≤ _ := by
        rw [← mul_sum]
        have := mul_le_mul_of_nonneg_left (spread_sum hy T hT) (by positivity : 0 ≤ 2 * ‖x‖^2)
        linarith

/-- The error in the squared contact lengths of `p + z`. -/
def residual (p : Fin n → E d) (z : Vel d n) : Edge n := edgeMap p z + edgeForm (pairsL 0 p) z z

theorem residual_apply {p : Fin n → E d} (hp : SepL p) (z : Vel d n) {a : Fin n × Fin n} (ha : a ∈ pairsL 0 p) :
    residual p z a = dist (p a.1 + z a.1) (p a.2 + z a.2) ^ 2 - 1 := by
  have h1 := contact_norm hp ha
  have e : p a.1 + z a.1 - (p a.2 + z a.2) = (p a.1 - p a.2) + (z a.1 - z a.2) := by abel
  rw [residual, PiLp.add_apply, edgeMap_apply, edgeForm_apply, if_pos ha, if_pos ha, dist_eq_norm, e,
    norm_add_sq_real, ← dist_eq_norm, h1, real_inner_self_eq_norm_sq]
  ring

theorem residual_norm {p : Fin n → E d} (hp : SepL p) (z : Vel d n) {δ : ℝ}
    (h : ∀ a ∈ pairsL 0 p, |dist (p a.1 + z a.1) (p a.2 + z a.2) ^ 2 - 1| ≤ δ) :
    ‖residual p z‖^2 ≤ (pairsL 0 p).card * δ^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, ← nsmul_eq_mul, ← sum_const,
    ← sum_filter_add_sum_filter_not univ (· ∈ pairsL 0 p), sum_eq_zero (s := univ.filter (· ∉ pairsL 0 p)), add_zero]
  · refine (sum_congr (by ext; simp) fun _ _ => rfl).trans_le (sum_le_sum (s := pairsL 0 p) fun a ha => ?_)
    rw [residual_apply hp z ha]
    exact sq_le_sq' (abs_le.mp (h a ha)).1 (abs_le.mp (h a ha)).2
  · intro a ha
    have := (mem_filter.mp ha).2
    rw [residual, PiLp.add_apply, edgeMap_apply, edgeForm_apply, if_neg this, if_neg this]; ring

/-- `β` is a lower bound for the least positive singular value of `D`. -/
def Conditioned (p : Fin n → E d) (β : ℝ) : Prop :=
  ∀ z ∈ (LinearMap.ker (edgeMap p))ᗮ, β * ‖z‖ ≤ ‖edgeMap p z‖

/-- First-order motions that are orthogonal to the trivial ones. -/
def flexes (p : Fin n → E d) : Submodule ℝ (Vel d n) := aligned p ⊓ LinearMap.ker (edgeMap p)

theorem edgeMap_zero {p : Fin n → E d} (hp : SepL p) {v : Vel d n} :
    edgeMap p v = 0 ↔ ∀ i j, dist (p i) (p j) = 1 → ⟪p i - p j, v i - v j⟫ = 0 := by
  constructor
  · intro h
    have key : ∀ i j, i < j → dist (p i) (p j) = 1 → ⟪p i - p j, v i - v j⟫ = 0 := by
      intro i j hij h1
      have ha : (i,j) ∈ pairsL 0 p := mem_pairsL.mpr ⟨hij,(hp.contact hij.ne).mpr h1⟩
      have h2 : edgeMap p v (i,j) = 0 := by rw [h]; rfl
      rw [edgeMap_apply, if_pos ha] at h2
      linarith
    intro i j h1
    rcases lt_trichotomy i j with h2 | h2 | h2
    · exact key i j h2 h1
    · rw [h2, dist_self] at h1; norm_num at h1
    · have := key j i h2 (by rw [dist_comm]; exact h1)
      rwa [← neg_sub (p i), ← neg_sub (v i), inner_neg_neg] at this
  · intro h
    ext a
    rw [edgeMap_apply]
    split_ifs with ha
    · rw [h _ _ (contact_norm hp ha), mul_zero]; rfl
    · rfl

theorem trivial_le_ker {p : Fin n → E d} (hp : SepL p) : trivialSpace p ≤ LinearMap.ker (edgeMap p) := by
  intro v hv
  rw [LinearMap.mem_ker, edgeMap_zero hp]
  exact contactMap_zero.mp (TrivialL.motion hv)

/-- An aligned field orthogonal to the flexes is orthogonal to all motions. -/
theorem orthogonal_ker {p : Fin n → E d} (hp : SepL p) {w : Vel d n} (hw : w ∈ aligned p) (h : w ∈ (flexes p)ᗮ) :
    w ∈ (LinearMap.ker (edgeMap p))ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro v hv
  obtain ⟨t,ht,s,hs,rfl⟩ := (trivialSpace p).exists_add_mem_mem_orthogonal v
  have h1 : s ∈ flexes p := by
    refine ⟨hs,?_⟩
    have := Submodule.sub_mem _ hv (trivial_le_ker hp ht)
    rwa [add_sub_cancel_left] at this
  rw [inner_add_left, (Submodule.mem_orthogonal _ _).mp hw t ht, (Submodule.mem_orthogonal _ _).mp h s h1, add_zero]

theorem lt_pairs (p : Fin n → E d) : ∀ a ∈ pairsL 0 p, a.1 < a.2 := fun _ ha => (mem_pairsL.mp ha).1

/-- Lemma `lem:localbounds`, first part. -/
theorem local_bound_linear {p : Fin n → E d} (hp : SepL p) (hn : 0 < n) (hK : flexes p = ⊥) {β : ℝ}
    (hβ : Conditioned p β) {z : Vel d n} (hz : z ∈ aligned p) (hr : ‖z‖ ≤ β / (2 * Real.sqrt (2*n))) :
    β * ‖z‖ / 2 ≤ ‖residual p z‖ := by
  have hB : 0 < Real.sqrt (2*n) := Real.sqrt_pos.mpr (by positivity)
  refine local_linear hB (norm_nonneg z) ?_ (hβ z (orthogonal_ker hp hz (by rw [hK]; simp))) hr
  have := edgeForm_bound (lt_pairs p) (x := z) (aligned_sum hz)
  linarith

/-- Lemma `lem:localbounds`, second part. -/
theorem local_bound_quadratic {p : Fin n → E d} (hp : SepL p) {β κ : ℝ} (h0 : 0 < β) (hβ : Conditioned p β)
    (hκ : 0 < κ) (hκB : κ ≤ Real.sqrt (2*n))
    (hQ : ∀ u ∈ flexes p, ∀ w, κ * ‖u‖^2 ≤ ‖edgeForm (pairsL 0 p) u u + edgeMap p w‖)
    {z : Vel d n} (hz : z ∈ aligned p) (hr : ‖z‖ ≤ κ * β / (16 * Real.sqrt (2*n)^2)) :
    κ * ‖z‖^2 / 2 ≤ ‖residual p z‖ :=
  local_quadratic (edgeMap p) (edgeForm (pairsL 0 p)) (fun x y => by
      ext a; rw [edgeForm_apply, edgeForm_apply]; simp only [real_inner_comm])
    (aligned p) (flexes p) inf_le_left (fun u hu => hu.2) h0 hκ hκB
    (fun x _ y hy => edgeForm_bound (lt_pairs p) (aligned_sum hy))
    (fun w hw h => hβ w (orthogonal_ker hp hw h)) hQ hz hr

#print axioms local_bound_linear
#print axioms local_bound_quadratic
#print axioms residual_norm
end ContactProofs.PaperA
