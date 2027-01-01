/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Components

/-! # Counting critical components in Lemma `lem:spectrum` -/

open Classical Matrix Finset
noncomputable section
namespace ContactProofs.PaperA

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Matrix ι ι ℝ}
variable {C : Finset ι} {u : ι → ℝ} {i j : ι}

/-- A nonnegative fixed vector vanishing at a vertex vanishes at its neighbors. -/
lemma zero_neighbor (hw : ∀ i j, 0 ≤ W i j) (hu : ∀ i, 0 ≤ u i)
    (hk : (1 - W) *ᵥ u = 0) (hij : 0 < W i j) (hi : u i = 0) : u j = 0 := by
  rw [sub_mulVec, one_mulVec, sub_eq_zero] at hk
  have hsum : ∑ k, W i k * u k = 0 := by
    change (W *ᵥ u) i = 0
    rw [← hk, hi]
  have hnn : ∀ k ∈ univ, 0 ≤ W i k * u k := fun k _ => mul_nonneg (hw i k) (hu k)
  have he := (sum_eq_zero_iff_of_nonneg hnn).mp hsum j (mem_univ j)
  exact (mul_eq_zero.mp he).resolve_left hij.ne'

/-- Zeros propagate along the entire component, even for signed null vectors. -/
theorem kernel_zero_iff (hs : W.IsHermitian) (hw : ∀ i j, 0 ≤ W i j)
    (hp : (1 - W).PosSemidef) (hk : (1 - W) *ᵥ u = 0)
    (h : Joined W i j) : u i = 0 ↔ u j = 0 := by
  have ha := abs_kernel hw hp hk
  have step {a b : ι} (hab : 0 < W a b) (hz : u a = 0) : u b = 0 := by
    apply abs_eq_zero.mp
    exact zero_neighbor (W := W) (i := a) (j := b) (u := fun k : ι => |u k|)
      hw (fun k => abs_nonneg (u k)) ha hab (abs_eq_zero.mpr hz)
  induction h with
  | rel a b hab =>
    have he : W b a = W a b := by simpa using hs.apply a b
    exact ⟨step hab, step (he.symm ▸ hab : 0 < W b a)⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Critical blocks admit a dependence strictly positive at each vertex. -/
theorem Critical.positive (hs : W.IsHermitian) (hw : ∀ i j, 0 ≤ W i j)
    (hp : (1 - W).PosSemidef) (hC : C ∈ components W) (hc : Critical W C) :
    ∃ v : ι → ℝ, Supported C v ∧ (∀ j ∈ C, 0 < v j) ∧ (1 - W) *ᵥ v = 0 := by
  obtain ⟨v, hv, hn, hk⟩ := hc.exists_kernel hp
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hn
  have hma : a ∈ C := by
    by_contra h
    exact ha (hv a h)
  refine ⟨fun j => |v j|, ?_, ?_, abs_kernel hw hp hk⟩
  · intro j hj
    simp [hv j hj]
  · intro j hj
    have hj' : Joined W a j := mem_piece.mp (by rwa [piece_eq hC hma])
    exact abs_pos.mpr fun hz => ha ((kernel_zero_iff hs hw hp hk hj').mpr hz)

lemma critical_of_nonzero_coord (hw : ∀ i j, 0 ≤ W i j) (hp : (1 - W).PosSemidef)
    (hk : (1 - W) *ᵥ u = 0) (hi : u i ≠ 0) : piece W i ∈ criticalParts W := by
  have hc := piece_mem W i
  refine mem_filter.mpr ⟨hc, critical_of_kernel hp (cut_supported _ u) ?_ ?_⟩
  · intro he
    apply hi
    simpa only [cut, ite_eq_left (self_mem_piece W i), Pi.zero_apply] using congrFun he i
  · rw [cut_shift hw hc, hk]
    funext j
    simp [cut]

/-- Lemma `lem:spectrum`. Sampling one coordinate per critical component
is an injective linear map on the kernel. -/
theorem nullity_le_critical (hs : W.IsHermitian) (hw : ∀ i j, 0 ≤ W i j)
    (hp : (1 - W).PosSemidef) :
    Module.finrank ℝ (1 - W).mulVecLin.ker ≤ (criticalParts W).card := by
  let K := (1 - W).mulVecLin.ker
  have hex (B : criticalParts W) : B.val.Nonempty :=
    component_nonempty (mem_filter.mp B.property).1
  let rep : criticalParts W → ι := fun B => (hex B).choose
  have hrep (B : criticalParts W) : rep B ∈ B.val := (hex B).choose_spec
  let f : K →ₗ[ℝ] (criticalParts W → ℝ) :=
    { toFun := fun x B => x.val (rep B)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    funext a
    by_contra hne
    have hdiff : (x.val - y.val) a ≠ 0 := sub_ne_zero.mpr hne
    have hk : (1 - W) *ᵥ (x.val - y.val) = 0 := by
      rw [← Matrix.mulVecLin_apply, ← LinearMap.mem_ker]
      exact K.sub_mem x.property y.property
    let B : criticalParts W := ⟨piece W a, critical_of_nonzero_coord hw hp hk hdiff⟩
    have hj : Joined W a (rep B) := mem_piece.mp (hrep B)
    apply hdiff
    apply (kernel_zero_iff hs hw hp hk hj).mpr
    exact sub_eq_zero.mpr (congrFun he B)
  have h := LinearMap.finrank_le_finrank_of_injective hf
  rw [Module.finrank_pi, Fintype.card_coe] at h
  exact h

/-- A singleton with zero diagonal cannot be critical. -/
lemma Critical.two_le (hd : ∀ i, W i i = 0) (hp : (1 - W).PosSemidef)
    (hc : Critical W C) : 2 ≤ C.card := by
  obtain ⟨v, hv, hn, hk⟩ := hc.exists_kernel hp
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hn
  have hma : a ∈ C := by
    by_contra h
    exact ha (hv a h)
  rw [sub_mulVec, one_mulVec, sub_eq_zero] at hk
  by_contra hsmall
  have hone : C.card ≤ 1 := by omega
  apply ha
  change v a = 0
  calc
    v a = (W *ᵥ v) a := congrFun hk a
    _ = 0 := by
      apply sum_eq_zero
      intro j _
      change W a j * v j = 0
      by_cases hj : j ∈ C
      · rw [card_le_one.mp hone j hj a hma, hd a, zero_mul]
      · rw [hv j hj, mul_zero]

/-- Lemma `lem:spectrum`, the matching bound on critical components. -/
theorem twice_critical_le (hd : ∀ i, W i i = 0) (hp : (1 - W).PosSemidef) :
    2 * (criticalParts W).card ≤ Fintype.card ι := by
  have hdis : (↑(criticalParts W) : Set (Finset ι)).PairwiseDisjoint id := by
    intro C hC D hD hne
    exact components_disjoint (W := W) (mem_filter.mp hC).1 (mem_filter.mp hD).1 hne
  calc
    _ = ∑ _C ∈ criticalParts W, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ C ∈ criticalParts W, (id C).card := by
      exact sum_le_sum fun C hC => Critical.two_le hd hp (mem_filter.mp hC).2
    _ = ((criticalParts W).biUnion id).card := (card_biUnion hdis).symm
    _ ≤ Fintype.card ι := card_le_univ _

#print axioms Critical.positive
#print axioms nullity_le_critical
#print axioms twice_critical_le

end ContactProofs.PaperA
