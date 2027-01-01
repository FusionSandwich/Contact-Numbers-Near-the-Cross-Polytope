/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Blocks
import ContactProofs.PaperA.Distance

/-! # Connectivity of the noncontact graph in the ambient space -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {X Y S R : Finset (E d)}

/-- Vertices of a matrix block as a subset of the ambient space. -/
def partPoints {X : Finset (E d)} (C : Finset X) : Finset (E d) :=
  C.image Subtype.val

variable {C D : Finset X}

theorem partPoints_subset (C : Finset X) : partPoints C ⊆ X := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  exact i.property

@[simp] theorem mem_partPoints (i : X) : i.val ∈ partPoints C ↔ i ∈ C := by
  constructor
  · intro h
    obtain ⟨j, hj, he⟩ := mem_image.mp h
    exact (Subtype.val_injective he : j = i) ▸ hj
  · exact fun hi => mem_image_of_mem _ hi

@[simp] theorem card_partPoints (C : Finset X) : (partPoints C).card = C.card :=
  card_image_of_injective _ Subtype.val_injective

theorem partPoints_disjoint (h : Disjoint C D) : Disjoint (partPoints C) (partPoints D) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  exact disjoint_left.mp h hi ((mem_partPoints i).mp hy)

/-- Connectivity stated as a crossing edge for every proper cut. The cut
may include ambient points outside the vertex set. -/
def Linked (S : Finset (E d)) : Prop :=
  S.Nonempty ∧ ∀ R : Finset (E d), (∃ y ∈ S, y ∈ R) → ¬ S ⊆ R →
    ∃ x ∈ S, x ∉ R ∧ ∃ y ∈ S, y ∈ R ∧ 1 < dist x y

/-- A property constant across positive edges is constant along a path. -/
theorem joined_iff {ι : Type*} {W : Matrix ι ι ℝ} {P : ι → Prop}
    (hstep : ∀ i j, 0 < W i j → (P i ↔ P j)) {i j : ι} (h : Joined W i j) :
    P i ↔ P j := by
  induction h with
  | rel i j hij => exact hstep i j hij
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Each positive-edge component of N is connected as a set of points. -/
theorem component_linked (hC : C ∈ components (N X)) : Linked (partPoints C) := by
  constructor
  · obtain ⟨i, hi⟩ := component_nonempty hC
    exact ⟨i.val, (mem_partPoints i).mpr hi⟩
  intro R hmeet hnot
  obtain ⟨y, hy, hyR⟩ := hmeet
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
  by_contra hn
  let P := fun j : X => j ∈ C ∧ j.val ∈ R
  have step (j k : X) (hjk : 0 < N X j k) (hj : P j) : P k := by
    have hk := (edge_mem_iff hC hjk).mp hj.1
    refine ⟨hk, ?_⟩
    by_contra hkr
    exact hn ⟨k.val, (mem_partPoints k).mpr hk, hkr, j.val, (mem_partPoints j).mpr hj.1,
      hj.2, (N_pos_iff X k j).mp (by rw [N_symm]; exact hjk)⟩
  have hinv (j k : X) (hjk : 0 < N X j k) : P j ↔ P k :=
    ⟨step j k hjk, step k j (by rw [N_symm]; exact hjk)⟩
  apply hnot
  intro x hx
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
  have hij : Joined (N X) i j := mem_piece.mp (by rwa [piece_eq hC hi])
  exact ((joined_iff (P := P) hinv hij).mp ⟨hi, hyR⟩).2

/-- Any linked subset of a larger configuration is contained in the
component of any of its vertices. -/
theorem Linked.subset_piece (hS : Linked S) (hSX : S ⊆ X) {i : X} (hi : i.val ∈ S) :
    S ⊆ partPoints (piece (N X) i) := by
  by_contra hn
  obtain ⟨x, hx, hxr, y, hy, hyr, hxy⟩ :=
    hS.2 _ ⟨i.val, hi, (mem_partPoints i).mpr (self_mem_piece _ _)⟩ hn
  let a : X := ⟨x, hSX hx⟩
  let b : X := ⟨y, hSX hy⟩
  have he : 0 < N X a b := (N_pos_iff X a b).mpr hxy
  exact hxr ((mem_partPoints a).mpr
    ((edge_mem_iff (piece_mem _ i) he).mpr ((mem_partPoints b).mp hyr)))

/-- Different components are joined by contacts in a separated configuration. -/
theorem between_parts (hX : Separated X) (hC : C ∈ components (N X))
    {i j : X} (hi : i ∈ C) (hj : j ∉ C) : dist i.val j.val = 1 := by
  have hn : i ≠ j := fun he => hj (he ▸ hi)
  have hl : 1 ≤ dist i.val j.val := hX i.property j.property (Subtype.val_injective.ne hn)
  exact hl.eq_or_lt.elim Eq.symm fun h =>
    (hj ((edge_mem_iff hC ((N_pos_iff X i j).mpr h)).mp hi)).elim

#print axioms component_linked
#print axioms Linked.subset_piece

end ContactProofs.PaperA
