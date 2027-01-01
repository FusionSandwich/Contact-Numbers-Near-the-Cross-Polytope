/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Statements

/-! # NEXT §2. Finite tests on a labelled noncontact graph

Zero denotes absence of an edge. The three possible edge colours are
below, equal to, and above the unit weight, in that order. The colour
is auxiliary data in the enumeration. A residue specifies only some
of the colours, and specifies every adjacency.
-/

open Finset
namespace ContactProofs.Next

abbrev Vertices (n : ℕ) := Finset (Fin n)
abbrev Colours (n : ℕ) := Fin n → Fin n → Fin 4

structure Graph (n : ℕ) where
  vertices : Vertices n
  colour : Colours n

variable {d n : ℕ}

namespace Test

variable (g : Colours n) (V P Q : Vertices n)

abbrev touch (i j : Fin n) := i ≠ j ∧ g i j = 0
abbrev hits (i : Fin n) (S : Vertices n) := ∃ j ∈ S, g i j ≠ 0

/-- Every cut separating two vertices is crossed. -/
abbrev connected :=
  ∀ T : Vertices n, (∃ y ∈ P, y ∈ T) → ¬ P ⊆ T →
    ∃ x ∈ P, x ∉ T ∧ ∃ y ∈ P, y ∈ T ∧ g x y ≠ 0

/-- The first alternative only needs a connected subset of the component. -/
abbrev dominates :=
  ∃ C : Vertices n, C ⊆ P ∧ 2 ≤ C.card ∧ connected g C ∧
    ∀ x ∈ V, x ∉ P → hits g x C

abbrev heavySide :=
  P.card = 2 → ∃ i ∈ P, ∃ j ∈ P, g i j = 3

/-- An external row with a unit entry and a zero at the two ends of
an anticomplete unit edge determines a weighted sum on P. -/
abbrev triggered (x : Fin n) :=
  ∃ a ∈ V, ∃ b ∈ V, g a b = 2 ∧ g x a = 2 ∧ touch g x b ∧
    ∀ i ∈ P, touch g a i ∧ touch g b i

abbrev criticalSide :=
  (∀ i ∈ P, ∀ j ∈ P, i ≠ j →
    (P.card = 2 → g i j = 2) ∧ (P.card ≠ 2 → g i j ≠ 2 ∧ g i j ≠ 3)) ∧
  ∀ x ∈ V, x ∉ P → triggered g V P x →
    ∀ i ∈ P, g x i ≠ 0 →
      ((∀ j ∈ P, j ≠ i → g x j = 0) →
        (P.card = 2 → g x i = 2) ∧ (P.card ≠ 2 → g x i = 3)) ∧
      (P.card = 2 → (∃ j ∈ P, j ≠ i ∧ g x j ≠ 0) → g x i = 1)

/-- A singleton intersection cannot meet either sign. This is implicit
in connectivity, size and exterior equality, so no strip order is needed. -/
abbrev pair (Y : Vertices n) :=
  ∃ A B : Vertices n, A ⊆ Y ∧ B ⊆ Y ∧ Disjoint A B ∧
    2 ≤ A.card ∧ 2 ≤ B.card ∧ connected g A ∧ connected g B ∧
    (∀ x ∈ V, x ∉ A → x ∉ B → (hits g x A ↔ hits g x B)) ∧
    if ∃ x ∈ A, hits g x B then heavySide g A ∧ heavySide g B
    else criticalSide g V A ∧ criticalSide g V B

abbrev supportAt (d : ℕ) :=
  ∀ Y : Vertices n, Y ⊆ V →
    (Y.card = d + 2 → dominates g V Y ∨ pair g V Y) ∧
    (Y.card = d + 3 → pair g V Y)

abbrev common (d : ℕ) :=
  ∀ i ∈ V, ∀ j ∈ V, g i j = 3 →
    (V.filter fun x => touch g i x ∧ touch g j x).card ≤ d

/-- Integer row combinations sufficient to exhibit full bordered row rank.
The positive and negative parts are bounded separately. Cofactors of a
known bordered minor have magnitude at most (d+2) factorial. -/
abbrev Mult (d n : ℕ) := Fin n → Fin (Nat.factorial (d + 2) + 1)

def diff (u v : Mult d n) (x : Fin n) : ℤ := (u x).val - (v x).val

def entry (x y : Fin n) : ℤ :=
  if x = y then 1 else if g x y = 2 then -1 else 0

def comb (u v : Mult d n) (i : Fin n) : ℤ :=
  ∑ x ∈ V, diff u v x * entry g x i

abbrev isolates (d : ℕ) (i : Fin n) :=
  ∃ u v : Mult d n, (∑ x ∈ V, diff u v x) = 0 ∧
    (∀ x ∈ V, diff u v x ≠ 0 → ∀ j ∈ P, g x j = 0 ∨ g x j = 2) ∧
    ∃ k ∈ P, comb g V u v i ≠ comb g V u v k ∧
      ∀ j ∈ P, j ≠ i → comb g V u v j = comb g V u v k

/-- Some coefficient of an affine dependence is nonzero. Its column
cannot be separated from a constant value on all the other columns. -/
abbrev rankAt (d : ℕ) :=
  ∀ Y : Vertices n, Y ⊆ V → Y.card = d + 2 → ∃ i ∈ Y, ¬ isolates g V Y d i

abbrev simple :=
  (∀ i ∈ V, g i i = 0) ∧ ∀ i ∈ V, ∀ j ∈ V, g i j = g j i

end Test

/-- A hereditary test on finite graphs. Every quantifier ranges over
vertices, subsets or bounded integer functions on the vertex set. -/
def Passes (d : ℕ) (G : Graph n) : Prop :=
  Test.simple G.colour G.vertices ∧
  ∀ V : Vertices n, V ⊆ G.vertices →
    Test.common G.colour V d ∧ Test.supportAt G.colour V d ∧ Test.rankAt G.colour V d

def Graph.restrict (G : Graph n) (V : Vertices n) : Graph n := ⟨V, G.colour⟩

/-- The same labels can be kept after an arbitrary sequence of deletions. -/
theorem Passes.restrict {G : Graph n} (h : Passes d G) {V : Vertices n}
    (hv : V ⊆ G.vertices) : Passes d (G.restrict V) :=
  ⟨⟨fun i hi => h.1.1 i (hv hi), fun i hi j hj => h.1.2 i (hv hi) j (hv hj)⟩,
   fun _ hw => h.2 _ (hw.trans hv)⟩

def edges (g : Colours n) (V : Vertices n) : ℕ :=
  (∑ x ∈ V, (V.filter fun y => g x y ≠ 0).card) / 2

end ContactProofs.Next
