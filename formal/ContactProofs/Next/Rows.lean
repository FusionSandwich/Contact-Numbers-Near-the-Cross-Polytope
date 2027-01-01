/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Basic
import ContactProofs.Next.Prereq.Restriction
import ContactProofs.PaperA.Propagation

/-! # Next values §2, affine dependences and the singleton rule

Coefficients are functions on the ambient space so that deleting zero entries
does not change their type. The row below is the action of Paper A's shifted
matrix, at the original contact distance one. -/

open Classical Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.Next
open PaperA

variable {d : ℕ} {X Y S T : Finset (E d)} {f : E d → ℝ} {x : E d}

def row (S : Finset (E d)) (f : E d → ℝ) (x : E d) : ℝ :=
  ∑ y ∈ S, (1 - dist x y ^ 2) * f y

theorem row_matrix (S : Finset (E d)) (f : E d → ℝ) (i : S) :
    row S f i.val = ((1 - N S) *ᵥ (fun j : S => f j.val)) i := by
  unfold row
  rw [← S.sum_attach, attach_eq_univ]
  simp only [mulVec, dotProduct, shift_entry]

def Lives (X S : Finset (E d)) (f : E d → ℝ) : Prop :=
  ∀ x ∈ X, f x ≠ 0 → x ∈ S

theorem Lives.restrict (h : Lives X S f) (hs : S ⊆ X) (x : E d) :
    row S f x = row X f x := by
  refine sum_subset hs fun y hy hn => ?_
  rw [show f y = 0 from Classical.byContradiction fun hne => hn (h y hy hne), mul_zero]

theorem row_neg (X : Finset (E d)) (f : E d → ℝ) (x : E d) :
    row X (-f) x = -row X f x := by simp [row, sum_neg_distrib]

/-- A singleton intersection with the closed noncontact neighbourhood.
The diagonal is included since a point does not touch itself. -/
def ForcedZero (S : Finset (E d)) (x y : E d) : Prop :=
  y ∈ S ∧ dist x y ≠ 1 ∧ ∀ z ∈ S, dist x z ≠ 1 → z = y

/-- An arbitrary finite sequence of the deletions from the support lemma. -/
inductive Strips (X Y : Finset (E d)) : Finset (E d) → Prop
  | refl : Strips X Y Y
  | step {S x y} : Strips X Y S → x ∈ X → ForcedZero S x y → Strips X Y (S.erase y)

theorem Strips.subset (h : Strips X Y S) : S ⊆ Y := by
  induction h with
  | refl => exact Subset.rfl
  | step _ _ _ ih => exact (erase_subset _ _).trans ih

theorem ForcedZero.vanish {y : E d} (h : ForcedZero S x y) (hr : row S f x = 0) :
    f y = 0 := by
  unfold row at hr
  rw [sum_eq_single_of_mem y h.1] at hr
  · refine (mul_eq_zero.mp hr).resolve_left ?_
    intro he
    apply h.2.1
    nlinarith [dist_nonneg (x := x) (y := y)]
  · intro z hz hne
    have hd : dist x z = 1 := Classical.byContradiction fun he => hne (h.2.2 z hz he)
    rw [hd, one_pow, sub_self, zero_mul]

theorem Strips.preserves (h : Strips X Y S) (hy : Y ⊆ X)
    (hl : Lives X Y f) (hr : ∀ x ∈ X, row X f x = 0) : Lives X S f := by
  induction h with
  | refl => exact hl
  | @step S x y h hx he hs =>
    intro z hz hn
    refine mem_erase.mpr ⟨?_, hs z hz hn⟩
    intro heq
    subst z
    exact hn (he.vanish ((hs.restrict (h.subset.trans hy) x).trans (hr x hx)))

/-- Nonzero signed coefficients with zero total and constant potential. -/
structure Dependence (X Y : Finset (E d)) (f : E d → ℝ) (c : ℝ) : Prop where
  lives : Lives X Y f
  nonzero : ∃ x ∈ X, f x ≠ 0
  total : ∑ x ∈ X, f x = 0
  rows : ∀ x ∈ X, row X f x = c

theorem Dependence.neg {c : ℝ} (h : Dependence X Y f c) : Dependence X Y (-f) (-c) := by
  obtain ⟨a, ha, hn⟩ := h.nonzero
  refine ⟨fun x hx he => h.lives x hx (by simpa using he), ⟨a, ha, by simpa using hn⟩,
    by simp [sum_neg_distrib, h.total], fun x hx => ?_⟩
  rw [row_neg, h.rows x hx]

theorem Dependence.pos {c : ℝ} (h : Dependence X Y f c) : ∃ x ∈ X, 0 < f x := by
  by_contra! hn
  obtain ⟨x, hx, he⟩ := h.nonzero
  exact (sum_neg' hn ⟨x, hx, lt_of_le_of_ne (hn x hx) he⟩).ne h.total

/-- Zero extension preserves both features of the shifted distance matrix. -/
private theorem lift_weighted {V : Type*} [AddCommGroup V] [Module ℝ V]
    (hy : Y ⊆ X) (u : Y → ℝ) (p : E d → V) :
    weighted (fun i : X => p i.val) (fun i => atPoint u i.val) =
      weighted (fun i : Y => p i.val) u := by
  have he := sum_on_subset hy (fun j : X => atPoint u j.val • p j.val)
    (fun j hj => by rw [show atPoint u j.val = 0 from dite_eq_right hj, zero_smul])
  rw [weighted_apply, weighted_apply, ← he]
  apply sum_congr rfl
  intro i _
  change atPoint u i.val • p i.val = u i • p i.val
  rw [atPoint_val]

private theorem lift_dep (hy : Y ⊆ X) {u : Y → ℝ} (hne : u ≠ 0)
    (hs : PaperA.total Y u = 0) (hm : moment Y u = 0) :
    Dependence X Y (atPoint u) (-(second Y u)) := by
  have hl : Lives X Y (atPoint u) := fun x _ hn => Classical.byContradiction fun h => hn (dite_eq_right h)
  have ht : (∑ i : X, atPoint u i.val) = 0 := by
    have he := sum_on_subset hy (fun j : X => atPoint u j.val)
      (fun j hj => dite_eq_right hj)
    rw [← he]
    change (∑ i : Y, atPoint u i.val) = 0
    simp only [atPoint_val]
    exact hs
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  refine ⟨hl, ⟨i.val, hy i.property, by rw [atPoint_val]; exact hi⟩, ?_, ?_⟩
  · rw [← X.sum_attach, attach_eq_univ]
    exact ht
  · intro x hx
    have hm' : moment X (fun j => atPoint u j.val) = 0 :=
      (lift_weighted hy u (fun y => y)).trans hm
    have h2 : second X (fun j => atPoint u j.val) = second Y u :=
      lift_weighted hy u (fun y => ‖y‖ ^ 2)
    exact (row_matrix X (atPoint u) ⟨x,hx⟩).trans (by
      rw [shift_mulVec, ht, hm', h2, inner_zero_right]
      ring)

/-- Next values §2. The first d+1 features impose the affine dependence. -/
theorem affine_rows (hy : Y ⊆ X) (hn : d + 2 ≤ Y.card) :
    ∃ f c, Dependence X Y f c ∧ c ≤ 0 := by
  let g := (PaperA.total Y).prod (moment Y)
  have hd : Module.finrank ℝ (ℝ × E d) < Module.finrank ℝ (Y → ℝ) := by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_pi, Fintype.card_coe,
      show Module.finrank ℝ (E d) = d from finrank_euclideanSpace_fin]
    omega
  obtain ⟨u, hu, he⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := g) hd)
  have hg := LinearMap.mem_ker.mp hu
  have h := lift_dep hy he (congrArg Prod.fst hg) (congrArg Prod.snd hg)
  rcases le_total (-(second Y u)) 0 with ht | ht
  · exact ⟨_, _, h, ht⟩
  · exact ⟨_, _, h.neg, neg_nonpos.mpr ht⟩

/-- Next values §2. One extra point kills the second moment as well. -/
theorem zero_rows (hy : Y ⊆ X) (hn : d + 3 ≤ Y.card) :
    ∃ f, Dependence X Y f 0 := by
  let g := ((PaperA.total Y).prod (second Y)).prod (moment Y)
  have hd : Module.finrank ℝ ((ℝ × ℝ) × E d) < Module.finrank ℝ (Y → ℝ) := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, Module.finrank_pi,
      Fintype.card_coe, show Module.finrank ℝ (E d) = d from finrank_euclideanSpace_fin]
    omega
  obtain ⟨u, hu, he⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := g) hd)
  have hg := LinearMap.mem_ker.mp hu
  have hs : PaperA.total Y u = 0 := congrArg (fun p => p.1.1) hg
  have ht : second Y u = 0 := congrArg (fun p => p.1.2) hg
  have h := lift_dep hy he hs (congrArg Prod.snd hg)
  rw [ht, neg_zero] at h
  exact ⟨_, h⟩

#print axioms Strips.preserves
#print axioms affine_rows
#print axioms zero_rows

end ContactProofs.Next
