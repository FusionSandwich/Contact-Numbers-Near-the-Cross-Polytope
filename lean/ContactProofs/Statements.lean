/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import Mathlib

/-!
# Statements of the theorems

This file contains proposition definitions. Only selected proofs are included. Results taken from the literature or
from an external computation appear in the namespace `Input`. A theorem that uses
one of them has it as an explicit hypothesis.
-/

open scoped BigOperators RealInnerProductSpace
open Classical

namespace ContactProofs

/-! ## Definitions -/

/-- Euclidean space of dimension `d`. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Different points are at distance at least one. -/
def Separated {d : ℕ} (X : Finset (E d)) : Prop :=
  (X : Set (E d)).Pairwise fun x y => 1 ≤ dist x y

/-- Number of contacts at `x`. -/
noncomputable def degree {d : ℕ} (X : Finset (E d)) (x : E d) : ℕ :=
  (X.filter fun y => dist x y = 1).card

/-- Number of unordered pairs at distance one. -/
noncomputable def contacts {d : ℕ} (X : Finset (E d)) : ℕ :=
  (X.offDiag.filter fun p => dist p.1 p.2 = 1).card / 2

/-- The contact counts of the separated sets of `n` points in dimension `d`. -/
def contactCounts (d n : ℕ) : Set ℕ :=
  {e | ∃ X : Finset (E d), X.card = n ∧ Separated X ∧ contacts X = e}

/-- `f_d(n) = m`. -/
def IsMaxContacts (d n m : ℕ) : Prop := IsGreatest (contactCounts d n) m

/-- `f_d(n)` as a function. -/
noncomputable def maxContacts (d n : ℕ) : ℕ := sSup (contactCounts d n)

/-- `N_X(x, r)`, the number of points of `X` in the closed ball. -/
noncomputable def ballCount {d : ℕ} (X : Finset (E d)) (x : E d) (r : ℝ) : ℕ :=
  (X.filter fun y => dist y x ≤ r).card

/-- `α_d`, the supremum of contacts per point. -/
noncomputable def alpha (d : ℕ) : ℝ :=
  sSup {t | ∃ Y : Finset (E d), Y.Nonempty ∧ Separated Y ∧
    t = (contacts Y : ℝ) / Y.card}

/-- `Δ(X) = α_d |X| - e(X)`. -/
noncomputable def loss {d : ℕ} (X : Finset (E d)) : ℝ :=
  alpha d * X.card - contacts X

/-- `τ` is the kissing number of dimension `d`. -/
def IsKissing (d τ : ℕ) : Prop :=
  IsGreatest {k | ∃ S : Finset (E d), S.card = k ∧ (∀ x ∈ S, ‖x‖ = 1) ∧ Separated S} τ

/-! ## Contact numbers, small and fixed offset -/

namespace Values

def line : Prop := ∀ n : ℕ, 1 ≤ n → IsMaxContacts 1 n (n - 1)

def simplex : Prop := ∀ d n : ℕ, 1 ≤ d → 1 ≤ n → n ≤ d + 1 → IsMaxContacts d n (n.choose 2)

def bipyramid : Prop := ∀ d : ℕ, 1 ≤ d → IsMaxContacts d (d + 2) ((d + 2).choose 2 - 1)

def strip : Prop := ∀ d k : ℕ, 3 ≤ d → 3 ≤ k → k ≤ d →
  IsMaxContacts d (d + k) ((d + k).choose 2 - k)

def stripPlane : Prop := IsMaxContacts 2 5 7

/-- At least `n - d` pairs do not touch. -/
def nearClique : Prop := ∀ d n : ℕ, 1 ≤ d → d + 3 ≤ n → ∀ X : Finset (E d),
  X.card = n → Separated X → contacts X + (n - d) ≤ n.choose 2

/-- `d + 1` is an odd square larger than one. -/
def OddSquare (d : ℕ) : Prop := ∃ m : ℕ, 1 ≤ m ∧ d = 4 * m * (m + 1)

noncomputable def twoDPlusThreeValue (d : ℕ) : ℕ :=
  if d = 5 then 57 else if OddSquare d then 2 * d ^ 2 + d + 3 else 2 * d ^ 2 + d + 1

def twoDPlusThree : Prop := ∀ d : ℕ, 5 ≤ d →
  IsMaxContacts d (2 * d + 3) (twoDPlusThreeValue d)

def eleven : Prop := IsMaxContacts 4 11 37
def f5_14 : Prop := IsMaxContacts 5 14 64
def f5_15 : Prop := IsMaxContacts 5 15 71
def f5_16 : Prop := IsMaxContacts 5 16 80
def f6_16 : Prop := IsMaxContacts 6 16 89
def f6_17 : Prop := IsMaxContacts 6 17 100
def f6_18 : Prop := IsMaxContacts 6 18 112

/-- Each contact survives `n - 2` of the `n` deletions of one point. -/
def deletion : Prop := ∀ d n U : ℕ, 3 ≤ n →
  (∀ e ∈ contactCounts d (n - 1), e ≤ U) → ∀ e ∈ contactCounts d n, e ≤ n * U / (n - 2)

/-- The trace bound at sixteen points. -/
def traceSixteen : Prop :=
  (∀ e ∈ contactCounts 5 15, e ≤ 71) → ∀ e ∈ contactCounts 5 16, e ≤ 80

/-- Gluing two extremal sets. -/
def glue : Prop := ∀ d a b p q : ℕ, 1 ≤ d → 1 ≤ a → 1 ≤ b →
  p ∈ contactCounts d a → q ∈ contactCounts d b → ∃ e ∈ contactCounts d (a + b), p + q + 1 ≤ e

/-- Surface term against the kissing number, every dimension and every size. -/
def surface : Prop := ∀ d τ : ℕ, 1 ≤ d → IsKissing d τ → ∀ X : Finset (E d), X.Nonempty →
  Separated X → (τ : ℝ) * (2 : ℝ)⁻¹ ^ d * (X.card : ℝ) ^ (((d : ℝ) - 1) / d)
    ≤ (τ : ℝ) / 2 * X.card - contacts X

end Values

/-! ## Packings with slow growth -/

namespace Thin

/-- The exponent `(d-1)/2 + 1/(16 m²)`, `m = ⌊d/2⌋ + 2`. -/
noncomputable def growthExponent (d : ℕ) : ℝ :=
  ((d : ℝ) - 1) / 2 + 1 / (16 * ((d / 2 + 2 : ℕ) : ℝ) ^ 2)

def uniformGrowth : Prop := ∀ (d : ℕ) (B : ℝ), 2 ≤ d → 1 ≤ B → ∃ c : ℝ, 0 < c ∧
  ∀ X : Finset (E d), Separated X →
    (∀ x ∈ X, ∀ r : ℝ, 1 ≤ r → (ballCount X x r : ℝ) ≤ B * r ^ growthExponent d) →
    c * X.card ≤ loss X

def positiveFraction : Prop := ∀ (d k : ℕ) (B δ : ℝ), 1 ≤ k → k ^ 2 + k + 1 ≤ d →
  1 ≤ B → 0 < δ → δ ≤ 1 → ∃ L c : ℝ, 1 ≤ L ∧ 0 < c ∧
  ∀ X A : Finset (E d), Separated X → A ⊆ X → δ * X.card ≤ A.card →
    (∀ a ∈ A, ∀ r : ℝ, 1 ≤ r → r ≤ L → (ballCount X a r : ℝ) ≤ B * r ^ k) →
    c * X.card ≤ loss X

def oneRadius : Prop := ∀ (d τ : ℕ) (R δ : ℝ), 2 ≤ d → IsKissing d τ → 2 * alpha d = τ →
  2 ≤ R → 0 < δ → δ ≤ 1 → ∀ X : Finset (E d), Separated X →
  δ * X.card ≤ ((X.filter fun a => (ballCount X a R : ℝ) ≤ (R - 1) ^ d / 2).card : ℝ) →
  δ * X.card / (4 * 5 ^ d * R) ≤ loss X

def slab : Prop := ∀ (d τ : ℕ) (H c : ℝ) (u : E d), 2 ≤ d → IsKissing d τ →
  2 * alpha d = τ → 0 ≤ H → ‖u‖ = 1 → ∀ X : Finset (E d), Separated X →
  (∀ x ∈ X, c ≤ ⟪u, x⟫ ∧ ⟪u, x⟫ ≤ c + H) →
  (X.card : ℝ) / (2 * 5 ^ d * (H + 1)) ≤ loss X

def planeRate : Prop := IsKissing 2 6 ∧ alpha 2 = 3

end Thin

/-! ## Loss against the true rate -/

namespace Rate

/-- `F_d(n) = ∑_{j=1}^d max{j, min(d,n)}`. -/
def floorValue (d n : ℕ) : ℕ := ∑ j ∈ Finset.Icc 1 d, max j (min d n)

def floor : Prop := ∀ d n : ℕ, 2 ≤ d → 1 ≤ n → ∀ X : Finset (E d), X.card = n →
  Separated X → (floorValue d n : ℝ) ≤ loss X

/-- `m` translation classes modulo a full lattice of periods. -/
def periodicHost : Prop := ∀ (d m : ℕ) (b : Module.Basis (Fin d) ℝ (E d)) (Z : Finset (E d)),
  2 ≤ d → 1 ≤ m → Z.card = m →
  (∀ x ∈ Z, ∀ y ∈ Z, ∀ v ∈ Submodule.span ℤ (Set.range b),
    x + v ≠ y → 1 ≤ dist (x + v) y) →
  (∀ x ∈ Z, ∀ y ∈ Z, x - y ∈ Submodule.span ℤ (Set.range b) → x = y) →
  ∀ X : Finset (E d),
    (∀ x ∈ X, ∃ z ∈ Z, x - z ∈ Submodule.span ℤ (Set.range b)) →
    ((X.card : ℝ) / m) ^ (((d : ℝ) - 1) / d) / 2 ≤ loss X

end Rate

/-! ## Twenty lines in dimension five -/

namespace Antipodal

/-- Unit vectors whose lines make angles of at least sixty degrees. -/
def Compatible {N : ℕ} (u : Fin N → E 5) : Prop :=
  (∀ i, ‖u i‖ = 1) ∧ ∀ i j, i ≠ j → |⟪u i, u j⟫| ≤ 1 / 2

/-- `L`, the sum of `t² (1/4 - t²)` over unordered pairs. -/
noncomputable def defect {N : ℕ} (u : Fin N → E 5) : ℝ :=
  ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2),
    ⟪u p.1, u p.2⟫ ^ 2 * (1 / 4 - ⟪u p.1, u p.2⟫ ^ 2)

noncomputable def e (i : Fin 5) : E 5 := EuclideanSpace.single i 1

/-- The twenty lines of the `D₅` roots. -/
def rootLines : Set (Submodule ℝ (E 5)) :=
  {l | ∃ a b : Fin 5, a < b ∧ (l = Submodule.span ℝ {e a + e b} ∨ l = Submodule.span ℝ {e a - e b})}

def IsModel {N : ℕ} (u : Fin N → E 5) : Prop :=
  ∃ g : E 5 ≃ₗᵢ[ℝ] E 5, Set.range (fun i => Submodule.span ℝ {g (u i)}) = rootLines

def size : Prop := ∀ (N : ℕ) (u : Fin N → E 5), Compatible u → N ≤ 20

def attained : Prop := ∃ u : Fin 20 → E 5, Compatible u ∧ IsModel u

def gap : Prop := ∀ u : Fin 20 → E 5, Compatible u → defect u ≤ 1 / 1000 → IsModel u

def saturation : Prop := ∀ x : E 5,
  (∀ a b : Fin 5, a < b → |⟪x, e a + e b⟫| ≤ √2 / 2 ∧ |⟪x, e a - e b⟫| ≤ √2 / 2) →
  ‖x‖ ^ 2 ≤ 5 / 8

/-- Outcome of the four-point certificate computation (Proposition A). -/
def Input.certificate : Prop := ∀ u : Fin 20 → E 5, Compatible u →
  defect u < 2225 / 10 ^ 11

def uniqueness : Prop := Input.certificate → ∀ u : Fin 20 → E 5, Compatible u → IsModel u

end Antipodal

/-! ## Crystallisation -/

namespace Crystal

def D4 : Set (E 4) := {x | ∃ z : Fin 4 → ℤ, Even (∑ i, z i) ∧ ∀ i, x i = z i / √2}

/-- Coordinates `z i / 2`, all integral or all half-integral, with even sum. -/
def E8 : Set (E 8) := {x | ∃ z : Fin 8 → ℤ, (∀ i j, z i % 2 = z j % 2) ∧
  (∑ i, z i) % 4 = 0 ∧ ∀ i, x i = z i / (2 * √2)}

/-- The generators of the extended binary Golay code. Positions `0,…,22` carry a
translate of the nonzero squares modulo 23. Position 23 is the parity check. -/
def golayRow (s : ZMod 23) : Fin 24 → ZMod 2 := fun i =>
  if i.val < 23 then (if ∃ t : ZMod 23, t ≠ 0 ∧ t ^ 2 + s = (i.val : ZMod 23) then 1 else 0)
  else 1

def golay : Submodule (ZMod 2) (Fin 24 → ZMod 2) := Submodule.span _ (Set.range golayRow)

/-- The Leech lattice with minimum distance one. -/
def leech : Set (E 24) := {x | ∃ (z : Fin 24 → ℤ) (m : ℤ),
  (∀ i, z i % 2 = m % 2) ∧ (∑ i, z i) % 8 = (4 * m) % 8 ∧
  (∀ k : ℤ, (fun i => if z i % 4 = k % 4 then (1 : ZMod 2) else 0) ∈ golay) ∧
  ∀ i, x i = z i / (4 * √2)}

/-- A Barlow packing with stacking `c`. Consecutive layers differ by `±1` hole shifts. -/
noncomputable def barlowPoint (c : ℤ → ℤ) (i j k : ℤ) : E 3 :=
  !₂[(i : ℝ) + j / 2 + c k / 2, √3 / 2 * j + √3 / 6 * c k, √(2 / 3) * k]

def barlow (c : ℤ → ℤ) : Set (E 3) := {x | ∃ i j k : ℤ, x = barlowPoint c i j k}

/-- The complete hosts in each dimension, before moving them. -/
def models : (d : ℕ) → Set (Set (E d))
  | 3 => {P | ∃ c : ℤ → ℤ, (∀ k, c (k + 1) - c k = 1 ∨ c (k + 1) - c k = -1) ∧ P = barlow c}
  | 4 => {D4}
  | 8 => {E8}
  | 24 => {leech}
  | _ => ∅

/-- A host is a rigid image of a model. -/
def IsHost {d : ℕ} (P : Set (E d)) : Prop :=
  ∃ M ∈ models d, ∃ g : E d ≃ᵢ E d, P = g '' M

def tau : ℕ → ℕ
  | 3 => 12 | 4 => 24 | 8 => 240 | 24 => 196560 | _ => 0

/-- `D(X) = (τ/2) N - E(X)`. -/
noncomputable def deficit {d : ℕ} (X : Finset (E d)) : ℝ := (tau d : ℝ) / 2 * X.card - contacts X

/-- `ξ = f_d(N) - E(X)`. -/
noncomputable def excess {d : ℕ} (X : Finset (E d)) : ℝ :=
  (maxContacts d X.card : ℝ) - contacts X

noncomputable def defects {d : ℕ} (X : Finset (E d)) : Finset (E d) :=
  X.filter fun x => degree X x < tau d

/-- `F_X(r)`, the number of points within `r` of a defect. -/
noncomputable def nearDefect {d : ℕ} (X : Finset (E d)) (r : ℝ) : ℕ :=
  (X.filter fun x => ∃ z ∈ defects X, dist x z ≤ r).card

/-- The window of radius `l` at `x` is cut from one host. -/
def Window {d : ℕ} (X : Finset (E d)) (x : E d) (l : ℝ) : Prop :=
  ∃ P : Set (E d), IsHost P ∧
    (X : Set (E d)) ∩ Metric.closedBall x l = P ∩ Metric.closedBall x l

/-- The nearest neighbours of zero in `M`. -/
def star {d : ℕ} (M : Set (E d)) : Set (E d) := {x ∈ M | ‖x‖ = 1}

/-- A largest star is a rotated model star, and no star is larger. -/
def Input.starUnique (d : ℕ) (M : Set (E d)) : Prop :=
  ∀ S : Finset (E d), (∀ x ∈ S, ‖x‖ = 1) → Separated S →
    S.card ≤ tau d ∧ (S.card = tau d → ∃ g : E d ≃ₗᵢ[ℝ] E d, (S : Set (E d)) = g '' star M)

/-- Uniqueness of the 4600 common neighbours of a touching pair in dimension 24. -/
def Input.pairUnique24 : Prop := ∀ (u : E 24) (S : Finset (E 24)), ‖u‖ = 1 →
  (∀ x ∈ S, ‖x‖ = 1 ∧ dist x u = 1) → Separated S →
  S.card ≤ 4600 ∧ (S.card = 4600 → ∃ g : E 24 ≃ₗᵢ[ℝ] E 24, ∃ v ∈ star leech, g v = u ∧
    (S : Set (E 24)) = g '' {x ∈ star leech | dist x v = 1})

/-- Hales's inequality for the annulus `1 ≤ |v| ≤ 1.26`. -/
def Input.annulus : Prop := ∀ V : Finset (E 3), Separated V →
  (∀ v ∈ V, 1 ≤ ‖v‖ ∧ ‖v‖ ≤ 63 / 50) → ∑ v ∈ V, (63 / 50 - ‖v‖) / (13 / 50) ≤ 12

/-- Hales's classification of separated twelve-point stars. -/
def Input.twelve : Prop := ∀ S : Finset (E 3), S.card = 12 → (∀ x ∈ S, ‖x‖ = 1) →
  (∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y = 1 ∨ 63 / 50 ≤ dist x y) →
  ∃ c : ℤ → ℤ, c 0 = 0 ∧ (∀ k, c (k + 1) - c k = 1 ∨ c (k + 1) - c k = -1) ∧
    ∃ g : E 3 ≃ₗᵢ[ℝ] E 3, (S : Set (E 3)) = g '' star (barlow c)

/-- The literature inputs used in each dimension. -/
def Input.all : ℕ → Prop
  | 3 => Input.annulus ∧ Input.twelve
  | 4 => Input.starUnique 4 D4
  | 8 => Input.starUnique 8 E8
  | 24 => Input.starUnique 24 leech ∧ Input.pairUnique24
  | _ => False

def neighbourhoods (d : ℕ) : Prop := Input.all d → ∃ C : ℝ, 0 < C ∧
  ∀ X : Finset (E d), X.Nonempty → Separated X → ∀ r : ℝ, 1 ≤ r →
    (nearDefect X r : ℝ) ≤ C * (deficit X * r ^ (d - 1) + excess X * r ^ d)

/-- The explicit three-dimensional constant of the first version. -/
def neighbourhoodsThree : Prop := Input.all 3 →
  ∀ X : Finset (E 3), X.Nonempty → Separated X → ∀ r : ℝ, 1 ≤ r →
    (nearDefect X r : ℝ) ≤ 50000 * (deficit X * r ^ 2 + excess X * r ^ 3)

def strong (d : ℕ) : Prop := Input.all d → ∃ C : ℝ, 0 < C ∧
  ∀ X : Finset (E d), X.Nonempty → Separated X → ∀ r : ℝ, 1 ≤ r →
    (nearDefect X r : ℝ) ≤ C * (deficit X * r + r ^ d * Real.log (2 + r) + excess X * r ^ d)

/-- Exact windows around all but a vanishing share of the points of maximisers. -/
def windows (d : ℕ) : Prop := Input.all d →
  ∀ (X : ℕ → Finset (E d)) (l : ℕ → ℝ),
    (∀ N, (X N).card = N ∧ Separated (X N) ∧ contacts (X N) = maxContacts d N) →
    (∀ N, 1 ≤ l N) →
    Filter.Tendsto (fun N : ℕ => l N / (if d = 3 then (N : ℝ) ^ (1 / 6 : ℝ)
        else (N / Real.log (2 + N)) ^ (1 / d : ℝ))) Filter.atTop (nhds 0) →
    Filter.Tendsto (fun N : ℕ =>
        (((X N).filter fun x => ¬ Window (X N) x (l N)).card : ℝ) / N) Filter.atTop (nhds 0)

def neighbourhoodsAll : Prop := ∀ d ∈ ({3, 4, 8, 24} : Set ℕ), neighbourhoods d
def strongAll : Prop := ∀ d ∈ ({4, 8, 24} : Set ℕ), strong d
def windowsAll : Prop := ∀ d ∈ ({3, 4, 8, 24} : Set ℕ), windows d

end Crystal

end ContactProofs
