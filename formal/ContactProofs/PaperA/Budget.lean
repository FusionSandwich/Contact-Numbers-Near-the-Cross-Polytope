/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.SphereMisses
import ContactProofs.PaperA.CriticalSizes
import ContactProofs.PaperA.Growth

/-! # Equation (budget) in Lemma `lem:extract` -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {X Y Z : Finset (E d)} {c : E d}

/-- The entire intersection with the sphere of squared radius one half. -/
def sphereSlice (X : Finset (E d)) (c : E d) : Finset (E d) :=
  X.filter fun x => dist x c ^ 2 = 1 / 2

theorem slice_subset (X : Finset (E d)) (c : E d) : sphereSlice X c ⊆ X :=
  filter_subset _ _

theorem slice_sphere (X : Finset (E d)) (c : E d) : OnSphere (sphereSlice X c) c :=
  fun _ hx => (mem_filter.mp hx).2

theorem OnSphere.subset_slice (hc : OnSphere Y c) (hy : Y ⊆ X) : Y ⊆ sphereSlice X c :=
  fun y h => mem_filter.mpr ⟨hy h, hc y h⟩

theorem separated_subset (hX : Separated X) (hy : Y ⊆ X) : Separated Y := by
  intro a ha b hb hn
  exact hX (hy ha) (hy hb) hn

/-- The internal and external noncontacts together, before any size estimates. -/
theorem sphere_budget (hX : Separated X) (c : E d) :
    let Z := sphereSlice X c
    let A := criticalParts (N Z)
    (X.card - Z.card) * A.card + (∑ C ∈ A, (C.card - 1)) ≤ noncontacts X := by
  let Z := sphereSlice X c
  let A := criticalParts (N Z)
  have hz : Z ⊆ X := slice_subset X c
  have hZ := separated_subset hX hz
  have hc : OnSphere Z c := slice_sphere X c
  have hi : (∑ C ∈ A, (C.card - 1)) ≤ noncontacts Z :=
    component_budget (X := Z) (filter_subset _ _)
  have ho : noncontacts Z + (X.card - Z.card) * A.card ≤ noncontacts X := by
    refine outside_budget hz fun x hx hn => hc.misses_le hZ ?_
    exact fun he => hn (mem_filter.mpr ⟨hx, he⟩)
  change (X.card - Z.card) * A.card + (∑ C ∈ A, (C.card - 1)) ≤ noncontacts X
  exact (Nat.add_le_add le_rfl hi).trans ((Nat.add_comm _ _).le.trans ho)

/-- The simpler bound in (count) and (budget) using two vertices per component. -/
theorem sphere_budget_simple (hX : Separated X) (c : E d) :
    let Z := sphereSlice X c
    (X.card - Z.card + 1) * (criticalParts (N Z)).card ≤ noncontacts X := by
  let Z := sphereSlice X c
  have h := (slice_sphere X c).critical_cost
  change (X.card - Z.card + 1) * (criticalParts (N Z)).card ≤ noncontacts X
  rw [Nat.add_mul, one_mul]
  exact (Nat.add_le_add le_rfl h).trans (sphere_budget hX c)

/-- The sphere and inclusion in Lemma `lem:extract`, prior to counting edges. -/
theorem extract_center (hX : Separated X) (hy : Y ⊆ X) (hn : d + 2 ≤ Y.card)
    (h : ∀ C ∈ components (N Y), ¬ Supercritical (N Y) C) :
    ∃ c : E d, Y ⊆ sphereSlice X c := by
  have hY := separated_subset hX hy
  have hp := (psd_iff_no_supercritical (N_hermitian Y) (N_nonneg Y hY)).mpr h
  obtain ⟨c, hc⟩ := common_sphere Y hY hn hp
  exact ⟨c, hc.subset_slice hy⟩

#print axioms sphere_budget
#print axioms sphere_budget_simple
#print axioms extract_center

end ContactProofs.PaperA
