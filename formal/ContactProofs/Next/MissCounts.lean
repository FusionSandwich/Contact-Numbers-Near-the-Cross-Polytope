/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Next.Prereq.Missing
import ContactProofs.Values.Basics

/-! # Eleven §§3 and 5, noncontact counts for a path and a triangle -/

open Classical Finset
noncomputable section
namespace ContactProofs.Next

/-- Adding one point increases the miss count exactly when it is not touched. -/
theorem misses_insert {d : ℕ} (x : E d) {y : E d} {S : Finset (E d)} (hy : y ∉ S) :
    misses (insert y S) x = (if dist x y = 1 then 0 else 1) + misses S x := by
  have hi := degree_add_misses (insert y S) x
  rw [Values.deg_add hy, card_insert_of_notMem hy] at hi
  have hs := degree_add_misses S x
  split_ifs at hi ⊢ <;> omega

theorem misses_singleton {d : ℕ} (x y : E d) :
    misses {y} x = if dist x y = 1 then 0 else 1 := by
  have hi := misses_insert x (show y ∉ (∅ : Finset (E d)) by simp)
  rw [show misses ∅ x = 0 by simp [misses], Nat.add_zero] at hi
  exact hi

#print axioms misses_insert
#print axioms misses_singleton
end ContactProofs.Next
