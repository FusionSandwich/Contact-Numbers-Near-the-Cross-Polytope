/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Caps

/-! # The sign-word lemma and its application range -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

/-- Pairwise touching sign words. The even distance is 2k. Outside a prescribed
set of at least 4k positions every sign is positive. Choosing exactly 4k
available positions gives the unpadded words of the lemma. -/
def ManySigns : Prop :=
  ∀ j k : ℕ, 2*(j+1)^2 ≤ k → ∀ d : ℕ, ∀ T : Finset (Fin d), 4*k ≤ T.card →
    ∃ s : Fin (j+1) → Finset (Fin d), (∀ i, s i ⊆ T) ∧
      ∀ i l, i ≠ l → hamming (s i) (s l) = 2*k

variable {d j k : ℕ}

/-- The length and spacing inequalities in the construction. -/
theorem sign_range (hj : 1 ≤ j) (hd : 900*(j+2)^2 ≤ d)
    (hl : threshold d - 2 < (2:ℝ)*k) (hu : (2:ℝ)*k ≤ threshold d) :
    2*(j+1)^2 ≤ k ∧ 4*k + j ≤ d := by
  have hd' : 900*((j:ℝ)+2)^2 ≤ d := by exact_mod_cast hd
  have hr := root_sq d
  have hp := root_gt_one (show 1 ≤ d by nlinarith)
  have h₁ : (j:ℝ)+2 ≤ capRoot d := by
    by_contra! h
    have he := pow_le_pow_left₀ (by linarith : 0 ≤ capRoot d) h.le 2
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have h₂ : 8*capRoot d ≤ (d:ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) j,sq_nonneg (capRoot d - 8)]
  rw [threshold_eq] at hl hu
  have ha : 2*((j:ℝ)+1)^2 ≤ k := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hb : 4*(k:ℝ)+j ≤ d := by linarith
  exact ⟨by exact_mod_cast ha,by exact_mod_cast hb⟩

theorem even_threshold (ho : Values.OddSquare d) :
    ∃ k : ℕ, threshold d = 2*(k:ℝ) := by
  obtain ⟨m,_,rfl⟩ := ho
  exact ⟨m^2,by rw [threshold_odd]; push_cast <;> rfl⟩

theorem even_below (hd : 1 ≤ d) (ho : ¬ Values.OddSquare d) :
    ∃ k : ℕ, threshold d-2 < 2*(k:ℝ) ∧ 2*(k:ℝ) < threshold d := by
  let k := ⌊threshold d/2⌋₊
  have h₁ : (k:ℝ) ≤ threshold d/2 := Nat.floor_le (by have := threshold_pos hd; positivity)
  have h₂ : threshold d/2 < (k:ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨k,by linarith,lt_of_le_of_ne (by linarith) ?_⟩
  intro he
  exact ho (oddSquare_of_threshold hd (n := 2*k) (by push_cast; exact he.symm))

#print axioms sign_range
#print axioms even_below

end ContactProofs.PaperA
