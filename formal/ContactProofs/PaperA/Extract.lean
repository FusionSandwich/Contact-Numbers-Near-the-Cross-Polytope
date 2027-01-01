/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Budget
import ContactProofs.PaperA.AntipodalPairs
import ContactProofs.PaperA.Axes

/-! # Lemma `lem:extract` -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {X Y Z : Finset (E d)} {c : E d}

theorem OnSphere.full_cross (hc : OnSphere Z c) (hZ : Separated Z) (hn : Z.card = 2 * d) :
    Congruent (cross d) Z := by
  obtain ⟨p, hp, hm, hnorm, ho⟩ := hc.axes hZ hn
  exact congruent_of_axes hn p hp hm hnorm ho

/-- The size, budget and equality conclusions for the sphere through Y.
The integer comparison n − 2d ≤ i is written as n ≤ i + 2d to preserve
its equality case even when n is less than 2d. -/
def Extraction (X Y : Finset (E d)) (c : E d) : Prop :=
  let Z := sphereSlice X c
  let i := X.card - Z.card
  let A := criticalParts (N Z)
  let a := A.card
  let cost := i * a + ∑ C ∈ A, (C.card - 1)
  Y ⊆ Z ∧ OnSphere Z c ∧ X.card ≤ i + 2 * d ∧ i ≤ X.card - Y.card ∧
    X.card - i - d ≤ a ∧ 2 * a ≤ Z.card ∧ cost ≤ noncontacts X ∧
    (i + 1) * a ≤ cost ∧ (X.card = i + 2 * d → Congruent (cross d) Z)

theorem extraction_at (hX : Separated X) (hy : Y ⊆ sphereSlice X c) :
    Extraction X Y c := by
  let Z := sphereSlice X c
  have hc : OnSphere Z c := slice_sphere X c
  have hs : Z ⊆ X := slice_subset X c
  have hZ := separated_subset hX hs
  have hn : Z.card ≤ X.card := card_le_card hs
  have hm : Y.card ≤ Z.card := card_le_card hy
  have hu := hc.size_le hZ
  obtain ⟨hlo, hhi⟩ := hc.critical_bounds hZ
  unfold Extraction
  dsimp only
  refine ⟨hy, hc, ?_, ?_, ?_, hhi, sphere_budget hX c, ?_, ?_⟩
  · change X.card ≤ X.card - Z.card + 2 * d
    omega
  · change X.card - Z.card ≤ X.card - Y.card
    omega
  · rw [Nat.sub_sub_self hn]
    exact hlo
  · rw [Nat.add_mul, one_mul]
    exact Nat.add_le_add le_rfl hc.critical_cost
  · intro he
    change X.card = X.card - Z.card + 2 * d at he
    exact hc.full_cross hZ (by omega)

/-- Lemma `lem:extract`. The deleted count s is X.card − Y.card. -/
theorem extract (hX : Separated X) (hy : Y ⊆ X) (hn : d + 2 ≤ Y.card)
    (h : ∀ C ∈ components (N Y), ¬ Supercritical (N Y) C) :
    ∃ c : E d, Extraction X Y c := by
  obtain ⟨c, hc⟩ := extract_center hX hy hn h
  exact ⟨c, extraction_at hX hc⟩

def ExtractionLemma : Prop :=
  ∀ d : ℕ, ∀ X Y : Finset (E d), Separated X → Y ⊆ X → d + 2 ≤ Y.card →
    (∀ C ∈ components (N Y), ¬ Supercritical (N Y) C) → ∃ c, Extraction X Y c

theorem extraction_lemma : ExtractionLemma := by
  intro d X Y hX hy hn h
  exact extract hX hy hn h

#print axioms OnSphere.full_cross
#print axioms extraction_lemma

end ContactProofs.PaperA
