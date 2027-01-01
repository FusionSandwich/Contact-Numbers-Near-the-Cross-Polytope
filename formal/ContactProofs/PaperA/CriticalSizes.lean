/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Sphere
import ContactProofs.PaperA.Critical

/-! # Component sizes on the critical sphere -/

open Classical Matrix Finset
noncomputable section
namespace ContactProofs.PaperA

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Disjoint components use at most all available vertices. -/
theorem critical_sizes_le (W : Matrix ι ι ℝ) :
    (∑ C ∈ criticalParts W, C.card) ≤ Fintype.card ι := by
  have hd : (↑(criticalParts W) : Set (Finset ι)).PairwiseDisjoint id := by
    intro C hC D hD hne
    exact components_disjoint (W := W) (mem_filter.mp hC).1 (mem_filter.mp hD).1 hne
  exact (card_biUnion hd).symm.le.trans (card_le_univ _)

variable {d : ℕ} {Z : Finset (E d)} {c : E d}

theorem OnSphere.two_le (hc : OnSphere Z c) {C : Finset Z}
    (hC : C ∈ criticalParts (N Z)) : 2 ≤ C.card :=
  Critical.two_le (N_diag Z) hc.psd (mem_filter.mp hC).2

theorem OnSphere.critical_bounds (hc : OnSphere Z c) (hZ : Separated Z) :
    Z.card - d ≤ (criticalParts (N Z)).card ∧
      2 * (criticalParts (N Z)).card ≤ Z.card := by
  constructor
  · exact hc.nullity.trans (nullity_le_critical (N_hermitian Z) (N_nonneg Z hZ) hc.psd)
  · simpa only [Fintype.card_coe] using twice_critical_le (N_diag Z) hc.psd

theorem OnSphere.size_le (hc : OnSphere Z c) (hZ : Separated Z) : Z.card ≤ 2 * d := by
  obtain ⟨hl, hu⟩ := hc.critical_bounds hZ
  omega

theorem OnSphere.full_count (hc : OnSphere Z c) (hZ : Separated Z) (hn : Z.card = 2 * d) :
    (criticalParts (N Z)).card = d := by
  obtain ⟨hl, hu⟩ := hc.critical_bounds hZ
  omega

/-- Equality in the size bound forces every critical component to be a pair. -/
theorem OnSphere.full_pairs (hc : OnSphere Z c) (hZ : Separated Z) (hn : Z.card = 2 * d) :
    ∀ C ∈ criticalParts (N Z), C.card = 2 := by
  have hlo : ∀ C ∈ criticalParts (N Z), 2 ≤ C.card := fun _ hC => hc.two_le hC
  have hu := critical_sizes_le (N Z)
  rw [Fintype.card_coe, hn] at hu
  have he : (∑ _C ∈ criticalParts (N Z), (2 : ℕ)) =
      ∑ C ∈ criticalParts (N Z), C.card := by
    refine le_antisymm (sum_le_sum hlo) ?_
    simpa only [sum_const, smul_eq_mul, hc.full_count hZ hn, Nat.mul_comm d 2] using hu
  exact fun C hC => ((sum_eq_sum_iff_of_le hlo).mp he C hC).symm

theorem OnSphere.critical_cost (hc : OnSphere Z c) :
    (criticalParts (N Z)).card ≤ ∑ C ∈ criticalParts (N Z), (C.card - 1) := by
  calc
    _ = ∑ _C ∈ criticalParts (N Z), (1 : ℕ) := by simp
    _ ≤ _ := sum_le_sum fun C hC => by have := hc.two_le hC; omega

#print axioms OnSphere.full_pairs
#print axioms OnSphere.critical_cost

end ContactProofs.PaperA
