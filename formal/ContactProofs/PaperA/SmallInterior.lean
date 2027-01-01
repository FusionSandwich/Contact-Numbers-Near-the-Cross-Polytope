/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.SmallTable
import ContactProofs.PaperA.QuadExclusion
import ContactProofs.PaperA.SphereLemma
import ContactProofs.PaperA.ThreeBudget
import ContactProofs.PaperA.Depth

/-! # Exclusion of every larger sphere in dimensions six and seven -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {X : Finset (E d)} {c : E d}

/-- All three interior rows in Section three_small. -/
theorem small_interior (hd : d = 6 ∨ d = 7) (hn : X.card = 2*d+3)
    (hX : Separated X) (he : noncontacts X ≤ 4*d+1)
    (hy : d+4 ≤ (sphereSlice X c).card) : ContainsCross X := by
  let Z := sphereSlice X c
  let q := (criticalParts (N Z)).card
  have hs : OnSphere Z c := slice_sphere X c
  have hz : Z ⊆ X := slice_subset _ _
  have hZ := separated_subset hX hz
  have hmax := hs.size_le hZ
  have hq : Z.card-d ≤ q := (hs.critical_bounds hZ).1
  have hi : q ≤ noncontacts Z :=
    hs.critical_cost.trans (component_budget (X := Z) (filter_subset _ _))
  have hb : noncontacts Z + (X.card-Z.card)*q ≤ noncontacts X := by
    refine outside_budget hz fun x hx h => hs.misses_le hZ ?_
    exact fun hh => h (mem_filter.mpr ⟨hx,hh⟩)
  change d+4 ≤ Z.card at hy
  by_cases hfull : Z.card = 2*d
  · exact (containsCross_iff _).mpr ⟨Z,hz,hs.full_cross hZ hfull⟩
  rcases small_rows hd (i := X.card-Z.card) (by omega) (by omega)
      (q := q) (by omega) hi he hb with ⟨ht,hc,ha⟩|⟨ht,hc,ha⟩
  · exact (tight_impossible (c := c) (by omega) (by omega) hX (a := q)
      (by omega) (show Z.card = d+q by omega) rfl ht ha).elim
  · exact (no_quad (quad_data (c := c) hd hn hX he
      (show Z.card = d+4 by omega) hc ha)).elim

theorem small_deep (hd : d = 6 ∨ d = 7) (hn : X.card = 2*d+3)
    (hX : Separated X) (he : ThreeSparse X) : Deep X 1 := by
  intro Y hy hs
  by_contra h
  have hno : ∀ C ∈ components (N Y), ¬ Supercritical (N Y) C := by
    intro C hC hS
    exact h ⟨partPoints C,C,hC,hS,rfl⟩
  obtain ⟨c,hc⟩ := extract_center hX hy (by omega) hno
  exact no_three_core (by omega) hn hX he
    (small_interior (c := c) hd hn hX he.1 (hs.trans (card_le_card hc)))

/-- At the last possible deletion the surviving set is precisely the
full spherical section of X. -/
theorem small_endpoint (hd : d = 6 ∨ d = 7) (hn : X.card = 2*d+3)
    (hX : Separated X) (he : ThreeSparse X) :
    ∃ c, (sphereSlice X c).card = d+3 ∧
      (criticalParts (N (sphereSlice X c))).card = 3 ∧ (X \ sphereSlice X c).card = d := by
  obtain ⟨Y,hy,hy',h⟩ := depth_small (by omega) hn hX he.1
  obtain ⟨c,hc⟩ := extract_center hX hy (by omega) h
  have hh : (sphereSlice X c).card = d+3 := by
    have hmin := hy'.trans (card_le_card hc)
    by_contra! hh
    exact no_three_core (by omega) hn hX he
      (small_interior (c := c) hd hn hX he.1 (by omega))
  refine ⟨c,hh,?_,by rw [card_sdiff_of_subset (slice_subset X c),hn,hh]; omega⟩
  have hlo := ((slice_sphere X c).critical_bounds (separated_subset hX (slice_subset X c))).1
  have hq := sphere_budget_simple hX c
  try dsimp only at hq
  rw [show X.card-(sphereSlice X c).card = d by omega] at hq
  exact three_end_count hd (by omega) (hq.trans he.1)

#print axioms small_interior
#print axioms small_deep
#print axioms small_endpoint

end ContactProofs.PaperA
