/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.CriticalSizes
import ContactProofs.PaperA.Connected
import ContactProofs.PaperA.SphereBalance

/-! # Orthogonal antipodal pairs in the equality case of Lemma `lem:extract` -/

open Classical Matrix Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {Z : Finset (E d)} {c : E d}

theorem OnSphere.norm_sq (hc : OnSphere Z c) (i : Z) : ‖i.val - c‖ ^ 2 = 1 / 2 := by
  rw [← dist_eq_norm]
  exact hc _ i.property

theorem OnSphere.orthogonal (hc : OnSphere Z c) (hZ : Separated Z)
    {C : Finset Z} (hC : C ∈ components (N Z))
    {i j : Z} (hi : i ∈ C) (hj : j ∉ C) :
    ⟪i.val - c, j.val - c⟫ = 0 := by
  have h := hc.gram i j
  rw [shift_entry, between_parts hZ hC hi hj] at h
  linarith

/-- Two strictly positive coefficients in a dependence on the sphere are equal. -/
lemma dependence_pair {a b : E d} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (ha : ‖a‖ ^ 2 = 1 / 2) (hb : ‖b‖ ^ 2 = 1 / 2) (hz : s • a + t • b = 0) :
    b = -a := by
  have hn : ‖a‖ = ‖b‖ := by nlinarith [norm_nonneg a, norm_nonneg b]
  have hpos : 0 < ‖b‖ := by nlinarith [norm_nonneg b]
  have he : s • a = -(t • b) := eq_neg_of_add_eq_zero_left hz
  have he' := congrArg norm he
  rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hs, abs_of_pos ht, hn] at he'
  have hst := mul_right_cancel₀ hpos.ne' he'
  rw [hst, ← smul_add] at hz
  have h0 := (smul_eq_zero.mp hz).resolve_left ht.ne'
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h0)

/-- A critical pair consists of antipodes, in the original coordinates. -/
theorem OnSphere.antipodal (hc : OnSphere Z c) (hZ : Separated Z)
    {i j : Z} (hne : i ≠ j) (hp : ({i,j} : Finset Z) ∈ criticalParts (N Z)) :
    j.val - c = -(i.val - c) := by
  obtain ⟨hm, hh⟩ := mem_filter.mp hp
  obtain ⟨v, hs, hv, hk⟩ := Critical.positive (N_hermitian Z) (N_nonneg Z hZ) hc.psd hm hh
  have hz : (∑ k ∈ ({i,j} : Finset Z), v k • (k.val - c)) = 0 := by
    rw [← hc.balance hk]
    apply sum_subset (subset_univ _)
    intro k _ h
    rw [hs k h, zero_smul]
  rw [sum_insert (by simp [hne]), sum_singleton] at hz
  exact dependence_pair (hv i (by simp)) (hv j (by simp)) (hc.norm_sq i) (hc.norm_sq j) hz

/-- Choose a representative of each critical pair when the sphere is full. -/
theorem OnSphere.axes (hc : OnSphere Z c) (hZ : Separated Z) (hn : Z.card = 2 * d) :
    ∃ p : Fin d → E d, (∀ i, p i + c ∈ Z) ∧ (∀ i, -p i + c ∈ Z) ∧
      (∀ i, ‖p i‖ ^ 2 = 1 / 2) ∧ (∀ i j, i ≠ j → ⟪p i, p j⟫ = 0) := by
  let A := criticalParts (N Z)
  let e : Fin d ≃ A := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_coe]
    exact (hc.full_count hZ hn).symm)
  have hex (a : Fin d) : ∃ i : Z, i ∈ (e a).val ∧ -(i.val - c) + c ∈ Z := by
    have hp : (e a).val ∈ criticalParts (N Z) := (e a).property
    obtain ⟨i, j, hij, he⟩ := card_eq_two.mp (hc.full_pairs hZ hn _ hp)
    rw [he] at hp
    refine ⟨i, by rw [he]; simp, ?_⟩
    rw [← hc.antipodal hZ hij hp, sub_add_cancel]
    exact j.property
  choose f hf using hex
  refine ⟨fun i => (f i).val - c, ?_, fun i => (hf i).2, fun i => hc.norm_sq (f i), ?_⟩
  · intro i
    rw [sub_add_cancel]
    exact (f i).property
  · intro i j hij
    have hi : (e i).val ∈ components (N Z) := (mem_filter.mp (e i).property).1
    have hj : (e j).val ∈ components (N Z) := (mem_filter.mp (e j).property).1
    have hne : (e i).val ≠ (e j).val := Subtype.val_injective.ne (e.injective.ne hij)
    exact hc.orthogonal hZ hi (hf i).1
      (fun h => disjoint_left.mp (components_disjoint hi hj hne) h (hf j).1)

#print axioms OnSphere.antipodal
#print axioms OnSphere.axes

end ContactProofs.PaperA
