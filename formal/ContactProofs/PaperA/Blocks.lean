/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Energy

/-! # Components of the graph of positive matrix entries -/

open Classical Matrix Finset
noncomputable section
namespace ContactProofs.PaperA

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Connectivity along positive edges, allowing paths of length zero. -/
abbrev Joined (W : Matrix ι ι ℝ) := Relation.EqvGen (fun i j => 0 < W i j)

/-- The vertices of the component of a given vertex. -/
def piece (W : Matrix ι ι ℝ) (i : ι) : Finset ι := univ.filter (Joined W i)

/-- All components, including isolated vertices. -/
def components (W : Matrix ι ι ℝ) : Finset (Finset ι) := univ.image (piece W)

/-- Vanishing outside a block. -/
def Supported (C : Finset ι) (u : ι → ℝ) : Prop := ∀ i, i ∉ C → u i = 0

/-- Restrict to a block and extend by zero. -/
def cut (C : Finset ι) (u : ι → ℝ) (i : ι) : ℝ := if i ∈ C then u i else 0

/-- Variational formulation of top eigenvalue greater than one. -/
def Supercritical (W : Matrix ι ι ℝ) (C : Finset ι) : Prop :=
  ∃ u : ι → ℝ, Supported C u ∧ energy W u < 0

/-- Variational formulation of top eigenvalue less than one. -/
def Subcritical (W : Matrix ι ι ℝ) (C : Finset ι) : Prop :=
  ∀ u : ι → ℝ, Supported C u → u ≠ 0 → 0 < energy W u

/-- The intervening case of top eigenvalue one. -/
def Critical (W : Matrix ι ι ℝ) (C : Finset ι) : Prop :=
  ¬ Supercritical W C ∧ ¬ Subcritical W C

def criticalParts (W : Matrix ι ι ℝ) : Finset (Finset ι) :=
  (components W).filter (Critical W)

variable {W : Matrix ι ι ℝ} {C D : Finset ι} {i j : ι}

@[simp] theorem mem_piece : j ∈ piece W i ↔ Joined W i j := by simp [piece]

@[simp] theorem self_mem_piece (W : Matrix ι ι ℝ) (i : ι) : i ∈ piece W i :=
  mem_piece.mpr (.refl i)

theorem piece_mem (W : Matrix ι ι ℝ) (i : ι) : piece W i ∈ components W :=
  mem_image_of_mem _ (mem_univ i)

theorem piece_eq (hC : C ∈ components W) (hi : i ∈ C) : piece W i = C := by
  obtain ⟨k, _, rfl⟩ := mem_image.mp hC
  have hki := mem_piece.mp hi
  ext j
  rw [mem_piece, mem_piece]
  exact ⟨fun h => .trans _ _ _ hki h, fun h => .trans _ _ _ (.symm _ _ hki) h⟩

theorem component_nonempty (hC : C ∈ components W) : C.Nonempty := by
  obtain ⟨i, _, rfl⟩ := mem_image.mp hC
  exact ⟨i, self_mem_piece W i⟩

theorem components_disjoint (hC : C ∈ components W) (hD : D ∈ components W)
    (hne : C ≠ D) : Disjoint C D := by
  refine disjoint_left.mpr fun _ hi hj => hne ?_
  exact (piece_eq hC hi).symm.trans (piece_eq hD hj)

theorem edge_mem_iff (hC : C ∈ components W) (hij : 0 < W i j) :
    i ∈ C ↔ j ∈ C := by
  have h : Joined W i j := .rel i j hij
  constructor
  · intro hi
    rw [← piece_eq hC hi]
    exact mem_piece.mpr h
  · intro hj
    rw [← piece_eq hC hj]
    exact mem_piece.mpr (.symm _ _ h)

theorem cut_supported (C : Finset ι) (u : ι → ℝ) : Supported C (cut C u) :=
  fun i hi => if_neg hi

theorem Supported.cut_eq {u : ι → ℝ} (hu : Supported C u) : cut C u = u := by
  funext i
  by_cases hi : i ∈ C
  · exact if_pos hi
  · simp [cut, hi, hu i hi]

/-- The zero extension commutes with the shifted matrix on a component. -/
theorem cut_shift (hw : ∀ i j, 0 ≤ W i j) (hC : C ∈ components W) (u : ι → ℝ) :
    (1 - W) *ᵥ cut C u = cut C ((1 - W) *ᵥ u) := by
  have h : W *ᵥ cut C u = cut C (W *ᵥ u) := by
    funext i
    change (∑ j, W i j * cut C u j) = if i ∈ C then ∑ j, W i j * u j else 0
    have ht : (if i ∈ C then ∑ j, W i j * u j else 0) =
        ∑ j, if i ∈ C then W i j * u j else 0 := by
      by_cases hi : i ∈ C <;> simp [hi]
    rw [ht]
    apply sum_congr rfl
    intro j _
    rcases (hw i j).eq_or_lt with hz | hp
    · simp [← hz]
    · simp [cut, edge_mem_iff hC hp, mul_ite]
  rw [sub_mulVec, one_mulVec, h, sub_mulVec, one_mulVec]
  funext i
  by_cases hi : i ∈ C <;> simp [cut, hi]

theorem Supported.shift (hw : ∀ i j, 0 ≤ W i j) (hC : C ∈ components W)
    {u : ι → ℝ} (hu : Supported C u) : Supported C ((1 - W) *ᵥ u) := by
  have h := cut_shift hw hC u
  rw [hu.cut_eq] at h
  rw [h]
  exact cut_supported _ _

end ContactProofs.PaperA
