/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import Lean

/-! Core-only finite integer lower-witness certificate. The exact source
rows are from V6Witnesses.lean at a4b1761ebf15663f244cca2cf141202d8054c5a4.
The metric transfer to Euclidean space and upper bounds remain separate. -/
namespace PaperA.V6.Core

def rows9 (i k : Nat) : Int :=
  if i < 18 then
    if k = i / 2 then (if i % 2 = 0 then 2 else -2) else 0
  else
    if k = 8 then 0 else if k = i - 18 then -1 else 1

def rows10 (i k : Nat) : Int :=
  if i < 20 then
    if k = i / 2 then (if i % 2 = 0 then 13 else -13) else 0
  else
    if k = 4 + (i - 20) then 1 else if k = i - 20 then -6 else 6

def sq9 (i j : Nat) : Int :=
  ((List.range 9).map fun k => (rows9 i k - rows9 j k)^2).sum

def sq10 (i j : Nat) : Int :=
  ((List.range 10).map fun k => (rows10 i k - rows10 j k)^2).sum

def count9 : Nat :=
  ((List.range 22).map fun i =>
     ((List.range 22).filter fun j => sq9 i j == 8).length).sum / 2

def count10 : Nat :=
  ((List.range 24).map fun i =>
     ((List.range 24).filter fun j => sq10 i j == 338).length).sum / 2

set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

theorem spacing9 : ∀ i j : Fin 22, i ≠ j → 8 ≤ sq9 i.val j.val := by decide +kernel

theorem spacing10 : ∀ i j : Fin 24, i ≠ j → 338 ≤ sq10 i.val j.val := by decide +kernel

theorem count9_exact : count9 = 182 := by decide +kernel

theorem count10_exact : count10 = 222 := by decide +kernel

-- The cardinal arithmetic converts the desired external noncontact bounds
-- to the contact upper bound, once covering all real configurations is proved.
theorem nine_upper_arithmetic (c : Nat) (h : 49 ≤ 231-c) : c ≤ 182 := by omega
theorem ten_upper_arithmetic (c : Nat) (h : 54 ≤ 276-c) : c ≤ 222 := by omega

#print axioms spacing9
#print axioms spacing10
#print axioms count9_exact
#print axioms count10_exact
#print axioms nine_upper_arithmetic
#print axioms ten_upper_arithmetic
end PaperA.V6.Core
