/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Next.Prereq.SphereMisses
import ContactProofs.PaperA.CriticalSizes
import ContactProofs.Values.Basics

/-! # Equation (budget) in Lemma `lem:extract` -/

open Classical Finset
noncomputable section
namespace ContactProofs.Next
open ContactProofs.PaperA

variable {d : ℕ} {X Y Z : Finset (E d)} {c : E d}

/-- The entire intersection with the sphere of squared radius one half. -/
def sphereSlice (X : Finset (E d)) (c : E d) : Finset (E d) :=
  X.filter fun x => dist x c ^ 2 = 1 / 2

theorem slice_subset (X : Finset (E d)) (c : E d) : sphereSlice X c ⊆ X :=
  filter_subset _ _

theorem slice_sphere (X : Finset (E d)) (c : E d) : OnSphere (sphereSlice X c) c :=
  fun _ hx => (mem_filter.mp hx).2

theorem subset_slice (hc : OnSphere Y c) (hy : Y ⊆ X) : Y ⊆ sphereSlice X c :=
  fun y h => mem_filter.mpr ⟨hy h, hc y h⟩

/-- The sphere and inclusion in Lemma `lem:extract`, prior to counting edges. -/
theorem extract_center (hX : Separated X) (hy : Y ⊆ X) (hn : d + 2 ≤ Y.card)
    (h : ∀ C ∈ components (N Y), ¬ Supercritical (N Y) C) :
    ∃ c : E d, Y ⊆ sphereSlice X c := by
  have hY := Values.sep_sub hX hy
  have hp := (psd_iff_no_supercritical (N_hermitian Y) (N_nonneg Y hY)).mpr h
  obtain ⟨c, hc⟩ := common_sphere Y hY hn hp
  exact ⟨c, subset_slice hc hy⟩

#print axioms extract_center

end ContactProofs.Next
