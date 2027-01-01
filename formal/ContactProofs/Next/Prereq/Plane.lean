/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Circle

/-! # Separated points on a small circle in a plane, Lemma `lem:geometry` -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.Next
open ContactProofs.PaperA

variable {ι : Type*} [Fintype ι]

private theorem coordinates_two {n : ℕ} (hn : n ≤ 2) :
    ∃ a b : E n → ℝ, (∀ x, ‖x‖ ^ 2 = a x ^ 2 + b x ^ 2) ∧
    ∀ x y, dist x y ^ 2 = (a x - a y) ^ 2 + (b x - b y) ^ 2 := by
  interval_cases n
  · exact ⟨fun _ => 0, fun _ => 0, by simp [EuclideanSpace.real_norm_sq_eq],
      by simp [EuclideanSpace.dist_sq_eq]⟩
  · exact ⟨fun x => x 0, fun _ => 0, by simp [EuclideanSpace.real_norm_sq_eq],
      by simp [EuclideanSpace.dist_sq_eq, Real.dist_eq, sq_abs]⟩
  · exact ⟨fun x => x 0, fun x => x 1, by simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two],
      by simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]⟩

/-- The planar part of Lemma `lem:geometry`, allowing smaller dimensions
and the degenerate radius zero. -/
theorem plane_bound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hd : Module.finrank ℝ V ≤ 2)
    (f : ι → V) {r : ℝ} (hr : r ≤ 2 / 3) (hn : ∀ i, ‖f i‖ ^ 2 = r)
    (hs : ∀ i j, i ≠ j → 1 ≤ dist (f i) (f j)) : Fintype.card ι ≤ 4 := by
  by_cases hp : 0 < r
  · let g := (stdOrthonormalBasis ℝ V).repr
    obtain ⟨a,b,hab,hab'⟩ := coordinates_two hd
    let x := fun i => a (g (f i))
    let y := fun i => b (g (f i))
    have hm (i : ι) : x i ^ 2 + y i ^ 2 = r := by
      rw [← hn i, ← g.norm_map (f i)]
      exact (hab _).symm
    apply Circle.bound x y hp hm
    intro i j hij
    have he : dist (f i) (f j) ^ 2 = (x i - x j)^2 + (y i - y j)^2 := by
      rw [← g.dist_map (f i) (f j)]
      exact hab' _ _
    nlinarith only [he, hs i j hij, hm i, hm j, hr,
      sq_nonneg (dist (f i) (f j) - 1)]
  · have hz (i : ι) : f i = 0 := by
      apply norm_eq_zero.mp
      nlinarith [hn i]
    by_contra! hh
    have ht : 1 < (univ : Finset ι).card := by rw [card_univ]; omega
    obtain ⟨i,_,j,_,hne⟩ := one_lt_card.mp ht
    have he := hs i j hne
    rw [hz, hz, dist_self] at he
    norm_num at he

/-- Any three separated points force squared circumradius at least 1/3. -/
theorem triple_radius {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a b c : V) {R : ℝ} (ha : ‖a‖ ^ 2 = R) (hb : ‖b‖ ^ 2 = R) (hc : ‖c‖ ^ 2 = R)
    (hab : 1 ≤ dist a b) (hac : 1 ≤ dist a c) (hbc : 1 ≤ dist b c) : 1 ≤ 3 * R := by
  have step (x y : V) (h : 1 ≤ dist x y) :
      1 ≤ ‖x‖ ^ 2 - 2 * ⟪x,y⟫ + ‖y‖ ^ 2 := by
    rw [← norm_sub_sq_real, ← dist_eq_norm]
    nlinarith
  have hp := sq_nonneg ‖a + b + c‖
  rw [norm_add_sq_real, norm_add_sq_real, inner_add_left] at hp
  linarith [step _ _ hab, step _ _ hac, step _ _ hbc]

#print axioms plane_bound
#print axioms triple_radius

end ContactProofs.Next
