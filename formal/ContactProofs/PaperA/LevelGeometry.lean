/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.LevelTools
import ContactProofs.PaperA.DimensionBudget
import ContactProofs.PaperA.Extract

/-! # Configurations without a core give reduced matrices -/

open Classical Matrix Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {X : Finset (E d)}

/-- A nonnegative vector whose image vanishes on its support determines a critical sphere, and
its image vanishes exactly at the points of that sphere. -/
theorem sphere_of_support {y : X → ℝ} (hy : ∀ i, 0 ≤ y i) (h0 : y ≠ 0)
    (hk : ∀ i, y i ≠ 0 → ((1 - N X) *ᵥ y) i = 0) :
    ∃ c : E d, ∀ i : X, ((1 - N X) *ᵥ y) i = 0 ↔ i.val ∈ sphereSlice X c := by
  have hs : 0 < ∑ i, y i := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h0
    exact sum_pos' (fun j _ => hy j) ⟨i,mem_univ i,lt_of_le_of_ne (hy i) (Ne.symm hi)⟩
  let s := ∑ i, y i
  let u : X → ℝ := s⁻¹ • y
  have hu : ∑ i, u i = 1 := by
    simp only [u,Pi.smul_apply,smul_eq_mul,← mul_sum]
    exact inv_mul_cancel₀ hs.ne'
  have hmul (i : X) : ((1 - N X) *ᵥ u) i = s⁻¹ * ((1 - N X) *ᵥ y) i := by
    simp only [u,mulVec_smul,Pi.smul_apply,smul_eq_mul]
  have he : energy (N X) u = 0 := by
    unfold energy
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : y i = 0
    · simp [u,hi]
    · rw [hmul,hk i hi,mul_zero,mul_zero]
  rw [energy_formula,hu] at he
  refine ⟨moment X u,fun i => ?_⟩
  have h1 := shift_mulVec X u i
  rw [hu] at h1
  have h2 : dist i.val (moment X u) ^ 2 = 1/2 - s⁻¹ * ((1 - N X) *ᵥ y) i := by
    rw [← hmul,h1,dist_eq_norm,norm_sub_sq_real]
    linarith
  have h3 : i.val ∈ sphereSlice X (moment X u) ↔ dist i.val (moment X u) ^ 2 = 1/2 := by
    rw [sphereSlice,mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨i.property,h⟩⟩
  rw [h3,h2]
  constructor
  · intro h; rw [h]; ring
  · intro h
    have : s⁻¹ * ((1 - N X) *ᵥ y) i = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (inv_pos.mpr hs).ne'

/-- The budgets of a section with between four and `d-1` outside points. -/
theorem four_interval {d i q k : ℕ} (hd : 11 ≤ d) (hi : 4 ≤ i) (hu : i+1 ≤ d)
    (hq : d+4 ≤ i+q) (he : k ≤ 5*d+3) (hb : (i+1)*q ≤ k)
    (hs : 2*d+4+i*q ≤ d+1+k+q) : i = 4 := by
  by_contra h
  by_cases h5 : i = 5
  · subst i; omega
  obtain ⟨a,rfl⟩ : ∃ a, i = 6+a := ⟨i-6,by omega⟩
  obtain ⟨b,rfl⟩ : ∃ b, d = 7+a+b := ⟨d-7-a,by omega⟩
  obtain ⟨c,rfl⟩ : ∃ c, q = 5+b+c := ⟨q-5-b,by omega⟩
  nlinarith [Nat.zero_le (a*b),Nat.zero_le (a*c)]

/-- A configuration with `2d+4` points and at most `5d+3` noncontacts either contains the core
or has a reduced distance matrix at level `d+2`. -/
theorem level_of_no_core (hd : 11 ≤ d) (hn : X.card = 2*d+4) (hX : Separated X)
    (he : noncontacts X ≤ 5*d+3) (hc : ¬ ContainsCross X) : Level (d+2) (1 - N X) where
  symm i j := by rw [shift_entry,shift_entry,dist_comm]
  off i j hij := by
    have := N_nonneg X hX i j
    rw [Matrix.sub_apply,Matrix.one_apply_ne hij]
    linarith
  one := ⟨fun _ => 1,fun _ => one_pos,fun u hu => centered X u (by simpa [dotProduct] using hu)⟩
  neg := by
    by_contra! h
    have hp : (1 - N X).PosSemidef := psd_of_energy (N_hermitian X) fun u =>
      (h (fun i => |u i|) fun _ => abs_nonneg _).trans (energy_abs_le (N_nonneg X hX) u)
    obtain ⟨c,hs⟩ := common_sphere X hX (by omega) hp
    have := hs.size_le hX
    omega
  null := by
    have := nullity X
    refine le_trans ?_ this
    omega
  sphere := by
    intro y hy h0 hk
    obtain ⟨c,hz⟩ := sphere_of_support hy h0 hk
    let Z := sphereSlice X c
    have hcard : (univ.filter fun i => ((1 - N X) *ᵥ y) i ≠ 0).card + Z.card = X.card := by
      have e1 := card_filter_add_card_filter_not (s := (univ : Finset X))
        (p := fun i => ((1 - N X) *ᵥ y) i ≠ 0)
      rw [card_univ,Fintype.card_coe] at e1
      rw [← e1]
      congr 1
      have hzx : Z ⊆ X := slice_subset X c
      refine (card_bij (fun i _ => i.val) (fun i hi => ?_) (fun _ _ _ _ h => Subtype.ext h)
        fun z hzz => ⟨⟨z,hzx hzz⟩,?_,rfl⟩).symm
      · exact (hz i).mp (not_not.mp (mem_filter.mp hi).2)
      · exact mem_filter.mpr ⟨mem_univ _,not_not.mpr ((hz ⟨z,hzx hzz⟩).mpr hzz)⟩
    by_contra! hlt
    let q := (criticalParts (N Z)).card
    have hs : OnSphere Z c := slice_sphere X c
    have hzx : Z ⊆ X := slice_subset _ _
    have hZ := separated_subset hX hzx
    have hmax := hs.size_le hZ
    have hq : Z.card-d ≤ q := (hs.critical_bounds hZ).1
    have hb : (X.card-Z.card+1)*q ≤ noncontacts X := sphere_budget_simple hX c
    have ht : X.card+(X.card-Z.card)*q ≤ d+1+noncontacts X+q := dimension_budget hX c
    have hi := four_interval hd (i := X.card-Z.card) (q := q)
      (by omega) (by omega) (by omega) he hb (by rw [← hn]; exact ht)
    exact hc ((containsCross_iff _).mpr ⟨Z,hzx,hs.full_cross hZ (by omega)⟩)

#print axioms level_of_no_core
end ContactProofs.PaperA
