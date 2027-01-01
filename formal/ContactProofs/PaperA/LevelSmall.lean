/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.LevelGeometry
import ContactProofs.PaperA.FrameGeometry

/-! # The reduced distance matrix in dimensions seven to ten -/

open Classical Matrix Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {X : Finset (E d)}

/-- With `d` points outside every critical sphere the distance matrix has level `d+2`. -/
theorem level_of_outside (hd : 1 ≤ d) (hn : X.card = 2*d+4) (hX : Separated X)
    (hs : ∀ c, (criticalParts (N (sphereSlice X c))).Nonempty → (sphereSlice X c).card + d ≤ X.card) :
    Level (d+2) (1 - N X) where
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
    by_cases hA : (criticalParts (N Z)).Nonempty
    · have := hs c hA
      change Z.card + d ≤ _ at this
      omega
    · have hc : OnSphere Z c := slice_sphere X c
      have h1 := (hc.critical_bounds (separated_subset hX (slice_subset X c))).1
      rw [not_nonempty_iff_eq_empty.mp hA,card_empty] at h1
      omega

/-- The bounds on the number of noncontacts used below. -/
theorem outside_small (hd : 7 ≤ d) (hd' : d ≤ 10) (hn : X.card = 2*d+4) (hX : Separated X)
    (he : noncontacts X ≤ 5*d+3) (h7 : d = 7 → noncontacts X ≤ 35)
    (h8 : d = 8 → noncontacts X ≤ 39) (hc : ¬ ContainsCross X) (c : E d)
    (hA : (criticalParts (N (sphereSlice X c))).Nonempty) :
    (sphereSlice X c).card + d ≤ X.card := by
  by_contra! hlt
  have hs : OnSphere (sphereSlice X c) c := slice_sphere X c
  have hzx : sphereSlice X c ⊆ X := slice_subset _ _
  have hZ := separated_subset hX hzx
  have hmax := hs.size_le hZ
  have hq := (hs.critical_bounds hZ).1
  have hb := sphere_budget_simple hX c
  try dsimp only at hb
  have hA' := card_pos.mpr hA
  by_cases h4 : (sphereSlice X c).card = 2*d
  · exact hc ((containsCross_iff _).mpr ⟨_,hzx,hs.full_cross hZ h4⟩)
  have tight : ∀ q, (criticalParts (N (sphereSlice X c))).card = q → (sphereSlice X c).card = d+q →
      Odd d → noncontacts X ≤ (X.card - (sphereSlice X c).card + 1)*q → False := by
    intro q h1 h2 h3 h5
    exact no_tight h3 hX hA' (by rw [h1]; exact h2) (by omega) (by rw [h1]; exact h5)
  have five : 9 ≤ d → (sphereSlice X c).card = d+5 →
      (criticalParts (N (sphereSlice X c))).card = 5 → False := fun h h1 h2 =>
    no_five h hX hn he h1 h2
  rw [hn] at hb tight hlt
  generalize (sphereSlice X c).card = z at *
  generalize (criticalParts (N (sphereSlice X c))).card = q at *
  generalize noncontacts X = k at *
  have hz : d+5 ≤ z := by omega
  have hz' : z < 2*d := by omega
  have hbound : ∀ a, a ≤ q → (2*d+4-z+1)*a ≤ k := fun a ha => (Nat.mul_le_mul_left _ ha).trans hb
  interval_cases d
  · have h7 := h7 rfl
    interval_cases z
    · have : q = 5 := by have := hbound 6; omega
      exact tight 5 this rfl (by decide) (by omega)
    · have := hbound 6 (by omega); omega
  · have h8 := h8 rfl
    interval_cases z
    · have := hbound 5 (by omega); omega
    · have := hbound 6 (by omega); omega
    · have := hbound 7 (by omega); omega
  · interval_cases z
    · have : q = 5 := by have := hbound 6; omega
      exact five le_rfl rfl this
    · have : q = 6 := by have := hbound 7; omega
      exact tight 6 this rfl (by decide) (by omega)
    · have := hbound 7 (by omega); omega
    · have : q = 8 := by have := hbound 9; omega
      exact tight 8 this rfl (by decide) (by omega)
  · interval_cases z
    · have : q = 5 := by have := hbound 6; omega
      exact five (by norm_num) rfl this
    · have := hbound 6 (by omega); omega
    · have := hbound 7 (by omega); omega
    · have := hbound 8 (by omega); omega
    · have := hbound 9 (by omega); omega

theorem level_small (hd : 7 ≤ d) (hd' : d ≤ 10) (hn : X.card = 2*d+4) (hX : Separated X)
    (he : noncontacts X ≤ 5*d+3) (h7 : d = 7 → noncontacts X ≤ 35)
    (h8 : d = 8 → noncontacts X ≤ 39) (hc : ¬ ContainsCross X) : Level (d+2) (1 - N X) :=
  level_of_outside (by omega) hn hX (outside_small hd hd' hn hX he h7 h8 hc)

#print axioms level_small
end ContactProofs.PaperA
