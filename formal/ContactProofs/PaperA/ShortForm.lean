/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.CompleteTwo

/-! # Quadratic forms of the excess matrix at a positive tolerance

Lemmas `lm:strong`, `lm:sphere` and `lm:absorb`, in variational qform. A lower bound for the
number of large eigenvalues is stated as a subspace on which the form is large. -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA.Tol

variable {ι : Type*} [Fintype ι] {d : ℕ} {δ : ℝ}

def qform (A : ι → ι → ℝ) (u : ι → ℝ) : ℝ := ∑ i, ∑ j, A i j * (u i * u j)
def nsq (u : ι → ℝ) : ℝ := ∑ i, u i ^ 2

/-- Squared-distance excess. -/
def exc (p : ι → E d) (i j : ι) : ℝ := if i = j then 0 else dist (p i) (p j) ^ 2 - 1

/-- The excess matrix with the short entries deleted. -/
def far (δ : ℝ) (p : ι → E d) (i j : ι) : ℝ :=
  if dist (p i) (p j) ^ 2 ≤ 1 + δ then 0 else exc p i j

/-- A subspace of dimension at least `q` of vectors supported on `Y` where the form is large. -/
def Rich (A : ι → ι → ℝ) (Y : Finset ι) (q : ℕ) (c : ℝ) : Prop :=
  ∃ W : Submodule ℝ (ι → ℝ), q ≤ Module.finrank ℝ W ∧
    ∀ u ∈ W, (∀ i ∉ Y, u i = 0) ∧ c * nsq u ≤ qform A u

/-- An upper bound for the form on vectors supported on `Y`. -/
def Below (A : ι → ι → ℝ) (Y : Finset ι) (c : ℝ) : Prop :=
  ∀ u : ι → ℝ, (∀ i ∉ Y, u i = 0) → qform A u ≤ c * nsq u

theorem nsq_nonneg (u : ι → ℝ) : 0 ≤ nsq u := sum_nonneg fun _ _ => sq_nonneg _

theorem nsq_eq_zero {u : ι → ℝ} (h : nsq u = 0) : u = 0 := by
  ext i
  have := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h i (mem_univ i)
  simpa using this

theorem nsq_pos {u : ι → ℝ} (h : u ≠ 0) : 0 < nsq u :=
  lt_of_le_of_ne (nsq_nonneg u) fun he => h (nsq_eq_zero he.symm)

theorem nsq_abs (u : ι → ℝ) : nsq (fun i => |u i|) = nsq u := by simp [nsq]

theorem nsq_smul (c : ℝ) (u : ι → ℝ) : nsq (c • u) = c^2 * nsq u := by
  simp [nsq, mul_pow, mul_sum]

theorem form_smul (A : ι → ι → ℝ) (c : ℝ) (u : ι → ℝ) : qform A (c • u) = c^2 * qform A u := by
  simp only [qform, mul_sum, Pi.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem form_le_abs {A : ι → ι → ℝ} (hA : ∀ i j, 0 ≤ A i j) (u : ι → ℝ) :
    qform A u ≤ qform A fun i => |u i| :=
  sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (by rw [← abs_mul]; exact le_abs_self _) (hA i j)

theorem neg_form_le_abs {A : ι → ι → ℝ} (hA : ∀ i j, 0 ≤ A i j) (u : ι → ℝ) :
    -qform A u ≤ qform A fun i => |u i| := by
  unfold qform
  rw [← sum_neg_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_neg_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_neg]
  exact mul_le_mul_of_nonneg_left (by rw [← abs_mul]; exact neg_le_abs _) (hA i j)

theorem form_mono {A B : ι → ι → ℝ} (h : ∀ i j, A i j ≤ B i j) {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) :
    qform A u ≤ qform B u :=
  sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (h i j) (mul_nonneg (hu i) (hu j))

theorem sum_sq_le (u : ι → ℝ) : (∑ i, |u i|)^2 ≤ Fintype.card ι * nsq u := by
  have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset ι)) (f := fun i => |u i|)
  simpa [nsq] using this

/-- Two matrices whose entries differ by at most `δ`. -/
theorem form_close {A B : ι → ι → ℝ} (h0 : 0 ≤ δ) (h : ∀ i j, |A i j - B i j| ≤ δ) (u : ι → ℝ) :
    |qform A u - qform B u| ≤ Fintype.card ι * δ * nsq u := by
  have h1 : qform A u - qform B u = ∑ i, ∑ j, (A i j - B i j) * (u i * u j) := by
    simp only [qform, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [h1]
  calc _ ≤ ∑ i, ∑ j, δ * (|u i| * |u j|) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right (h i j) (by positivity)
    _ = δ * (∑ i, |u i|)^2 := by
        rw [sq, sum_mul_sum, mul_sum]
        simp only [mul_sum]
    _ ≤ δ * (Fintype.card ι * nsq u) := mul_le_mul_of_nonneg_left (sum_sq_le u) h0
    _ = _ := by ring

section points
variable {p : ι → E d}

theorem exc_nonneg (hp : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j)) (i j : ι) : 0 ≤ exc p i j := by
  unfold exc
  split
  · exact le_refl _
  · rename_i h
    linarith [one_le_pow₀ (hp i j h) (n := 2)]

theorem exc_symm (i j : ι) : exc p i j = exc p j i := by
  simp only [exc, dist_comm (p i), eq_comm (a := i)]

theorem far_symm (i j : ι) : far δ p i j = far δ p j i := by
  simp only [far, dist_comm (p i), exc_symm i]

theorem far_nonneg (hp : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j)) (i j : ι) : 0 ≤ far δ p i j := by
  unfold far
  split
  · exact le_refl _
  · exact exc_nonneg hp i j

theorem far_diag (i : ι) : far δ p i i = 0 := by simp [far, exc]

theorem far_le (hp : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j)) (i j : ι) :
    far δ p i j ≤ exc p i j := by
  unfold far
  split
  · exact exc_nonneg hp i j
  · exact le_refl _

theorem exc_le (h0 : 0 ≤ δ) (i j : ι) : exc p i j ≤ far δ p i j + δ := by
  unfold far
  split
  · rename_i h
    unfold exc
    split <;> linarith
  · linarith

theorem far_close (h0 : 0 ≤ δ) (hp : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j)) (i j : ι) :
    |exc p i j - far δ p i j| ≤ δ := by
  rw [abs_le]
  constructor <;> linarith [far_le (δ := δ) hp i j, exc_le (p := p) h0 i j]

/-- The identity behind equation `eq:psd`, about any centre. -/
theorem form_excess (p : ι → E d) (o : E d) (u : ι → ℝ) :
    nsq u - qform (exc p) u = 2 * ‖∑ i, u i • (p i - o)‖^2 -
      2 * (∑ i, u i) * ∑ i, (‖p i - o‖^2 - 1/2) * u i := by
  have h1 : qform (exc p) u = ∑ i, ∑ j, (‖p i - o‖^2 + ‖p j - o‖^2 -
      2 * inner ℝ (p i - o) (p j - o) - 1) * (u i * u j) + nsq u := by
    have h2 : ∀ i j, exc p i j * (u i * u j) = (‖p i - o‖^2 + ‖p j - o‖^2 -
        2 * inner ℝ (p i - o) (p j - o) - 1) * (u i * u j) + if i = j then u i ^ 2 else 0 := by
      intro i j
      have h3 : p i - p j = (p i - o) - (p j - o) := by abel
      have h4 : dist (p i) (p j) ^ 2 = ‖p i - o‖^2 + ‖p j - o‖^2 - 2 * inner ℝ (p i - o) (p j - o) := by
        rw [dist_eq_norm, h3, norm_sub_sq_real]; ring
      unfold exc
      by_cases hij : i = j
      · subst hij
        rw [← h4]
        simp
        ring
      · rw [if_neg hij, if_neg hij, h4]; ring
    simp only [qform, h2, sum_add_distrib, sum_ite_eq, mem_univ, if_true, nsq]
  have h5 : ‖∑ i, u i • (p i - o)‖^2 = ∑ i, ∑ j, inner ℝ (p i - o) (p j - o) * (u i * u j) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  have h6 : (∑ i, u i) * ∑ i, (‖p i - o‖^2 - 1/2) * u i =
      ∑ i, ∑ j, ((‖p i - o‖^2 + ‖p j - o‖^2)/2 - 1/2) * (u i * u j) := by
    have a1 : (∑ i, u i) * ∑ i, (‖p i - o‖^2 - 1/2) * u i =
        ∑ i, ∑ j, (‖p j - o‖^2 - 1/2) * (u i * u j) := by
      rw [sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    have a2 : (∑ i, u i) * ∑ i, (‖p i - o‖^2 - 1/2) * u i =
        ∑ i, ∑ j, (‖p i - o‖^2 - 1/2) * (u i * u j) := by
      rw [mul_comm, sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    have a3 : ∑ i, ∑ j, ((‖p i - o‖^2 + ‖p j - o‖^2)/2 - 1/2) * (u i * u j) =
        ((∑ i, ∑ j, (‖p j - o‖^2 - 1/2) * (u i * u j)) +
          ∑ i, ∑ j, (‖p i - o‖^2 - 1/2) * (u i * u j))/2 := by
      simp only [← sum_add_distrib, sum_div]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [a3, ← a1, ← a2]; ring
  rw [h1, h5, mul_assoc, h6]
  simp only [mul_sum]
  rw [add_comm, sub_add_cancel_left, ← sum_neg_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_neg_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

/-- For vectors of sum zero the form is at most the identity. -/
theorem form_sum_zero (p : ι → E d) {u : ι → ℝ} (h : ∑ i, u i = 0) :
    qform (exc p) u ≤ nsq u := by
  have := form_excess p 0 u
  rw [h, mul_zero, zero_mul, sub_zero] at this
  linarith [sq_nonneg ‖∑ i, u i • (p i - 0)‖]

end points

/-- Vectors supported on `Y` in the kernel of a linear map. -/
theorem exists_kernel {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (Y : Finset ι) (L : (ι → ℝ) →ₗ[ℝ] V) :
    ∃ W : Submodule ℝ (ι → ℝ), Y.card - Module.finrank ℝ V ≤ Module.finrank ℝ W ∧
      ∀ u ∈ W, (∀ i ∉ Y, u i = 0) ∧ L u = 0 := by
  let R : (ι → ℝ) →ₗ[ℝ] ({i // i ∉ Y} → ℝ) := LinearMap.funLeft ℝ ℝ Subtype.val
  refine ⟨LinearMap.ker (R.prod L),?_,?_⟩
  · have h1 := (R.prod L).finrank_range_add_finrank_ker
    have h2 := (LinearMap.range (R.prod L)).finrank_le
    have h3 : Fintype.card {i // i ∉ Y} = Fintype.card ι - Y.card := by
      rw [Fintype.card_subtype_compl]; simp
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, h3] at h2
    rw [Module.finrank_fintype_fun_eq_card] at h1
    have := card_le_univ Y
    omega
  · intro u hu
    have h1 : R u = 0 ∧ L u = 0 := by simpa using hu
    exact ⟨fun i hi => congrFun h1.1 ⟨i,hi⟩,h1.2⟩

/-- A subspace of dimension larger than `|C|` has a nonzero vector vanishing on `C`. -/
theorem exists_vanish (W : Submodule ℝ (ι → ℝ)) (C : Finset ι) (h : C.card < Module.finrank ℝ W) :
    ∃ u ∈ W, u ≠ 0 ∧ ∀ i ∈ C, u i = 0 := by
  let R : W →ₗ[ℝ] (C → ℝ) := (LinearMap.funLeft ℝ ℝ (Subtype.val : C → ι)) ∘ₗ W.subtype
  have h1 : ¬ Function.Injective R := fun hi => by
    have := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this
    omega
  rw [← LinearMap.ker_eq_bot] at h1
  obtain ⟨u,hu,hne⟩ := (Submodule.ne_bot_iff _).mp h1
  exact ⟨u.val,u.property,fun he => hne (Subtype.ext he),
    fun i hi => congrFun (LinearMap.mem_ker.mp hu) ⟨i,hi⟩⟩

#print axioms form_excess
#print axioms exists_kernel
#print axioms exists_vanish

end ContactProofs.PaperA.Tol
