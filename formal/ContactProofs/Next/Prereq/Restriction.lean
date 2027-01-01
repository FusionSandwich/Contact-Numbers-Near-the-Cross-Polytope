/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Distance
import ContactProofs.PaperA.Blocks

/-! # Restriction and zero extension in the proof of Lemma `lem:block` -/

open Classical Finset Matrix
noncomputable section
namespace ContactProofs.Next
open ContactProofs.PaperA

variable {d : ℕ} {S T : Finset (E d)}

/-- Inclusion of vertex indices. -/
def incl (h : S ⊆ T) (x : S) : T := ⟨x.val, h x.property⟩

lemma incl_injective (h : S ⊆ T) : Function.Injective (incl h) :=
  fun _ _ he => Subtype.ext (congrArg (fun i : T => i.val) he)

/-- Evaluate an indexed vector on the whole ambient space by extending by zero. -/
def atPoint {S : Finset (E d)} (u : S → ℝ) (x : E d) : ℝ :=
  if hx : x ∈ S then u ⟨x, hx⟩ else 0

@[simp] theorem atPoint_val (u : S → ℝ) (x : S) : atPoint u x.val = u x :=
  dite_eq_left x.property

lemma sum_on_subset {M : Type*} [AddCommMonoid M] (h : S ⊆ T) (f : T → M) (hf : ∀ i : T, i.val ∉ S → f i = 0) :
    ∑ i : S, f (incl h i) = ∑ j : T, f j := by
  rw [← sum_image (incl_injective h).injOn]
  refine sum_subset (subset_univ _) fun j _ hj => hf j ?_
  intro hm
  exact hj (mem_image.mpr ⟨⟨j.val, hm⟩, mem_univ _, Subtype.ext rfl⟩)

/-- When the omitted coefficients vanish, each retained row is unchanged. -/
theorem restrict_row (h : S ⊆ T) {u : T → ℝ} (hu : ∀ i : T, i.val ∉ S → u i = 0)
    (a : S) :
    ((1 - N S) *ᵥ (u ∘ incl h)) a = ((1 - N T) *ᵥ u) (incl h a) := by
  have he := sum_on_subset h (fun j => (1 - N T) (incl h a) j * u j)
    (fun j hj => by rw [hu j hj, mul_zero])
  change (∑ i : S, (1 - N S) a i * u (incl h i)) =
    ∑ j : T, (1 - N T) (incl h a) j * u j
  rw [← he]
  apply sum_congr rfl
  intro i _
  rw [shift_entry, shift_entry]
  rfl

theorem restrict_energy (h : S ⊆ T) {u : T → ℝ} (hu : ∀ i : T, i.val ∉ S → u i = 0) :
    energy (N S) (u ∘ incl h) = energy (N T) u := by
  have he := sum_on_subset h (fun j => u j * ((1 - N T) *ᵥ u) j)
    (fun j hj => by rw [hu j hj, zero_mul])
  rw [energy, energy, dotProduct, dotProduct, ← he]
  apply sum_congr rfl
  intro i _
  rw [restrict_row h hu]
  rfl

theorem restrict_kernel (h : S ⊆ T) {u : T → ℝ} (hu : ∀ i : T, i.val ∉ S → u i = 0)
    (hk : (1 - N T) *ᵥ u = 0) : (1 - N S) *ᵥ (u ∘ incl h) = 0 := by
  funext a
  rw [restrict_row h hu, hk]
  rfl

theorem extend_energy (h : S ⊆ T) (u : S → ℝ) :
    energy (N T) (fun i : T => atPoint u i.val) = energy (N S) u := by
  let v : T → ℝ := fun i => atPoint u i.val
  have hv : ∀ i : T, i.val ∉ S → v i = 0 := fun i hi => dite_eq_right hi
  have he : v ∘ incl h = u := funext fun i => atPoint_val u i
  exact (restrict_energy h hv).symm.trans (congrArg (energy (N S)) he)

#print axioms restrict_kernel
#print axioms extend_energy

end ContactProofs.Next
