/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Statements

/-! # Exact integer data for equation `eq:exception`

The first six rows are the signed axes, followed by the four tetrahedral
points, then P and Q. The final row is the extension in dimension five.
Coordinates here are multiplied by `10√2`. -/

open Finset
namespace ContactProofs.PaperA

def exceptionRows : Fin 13 → Fin 5 → ℤ :=
  ![![10,0,0,0,0], ![-10,0,0,0,0], ![0,10,0,0,0], ![0,-10,0,0,0],
    ![0,0,10,0,0], ![0,0,-10,0,0],
    ![5,5,5,5,10], ![5,-5,-5,5,10], ![-5,5,-5,5,10], ![-5,-5,5,5,10],
    ![0,0,0,10,0], ![0,0,0,-6,8], ![0,0,0,0,-10]]

def rawSq (i j : Fin 13) : ℤ :=
  ∑ k : Fin 5, (exceptionRows i k - exceptionRows j k) ^ 2

def rawCount {n : ℕ} (f : Fin n → Fin 13) : ℕ :=
  (∑ i, ∑ j, if rawSq (f i) (f j) = 200 then 1 else 0) / 2

def tenIndex (i : Fin 10) : Fin 13 := ⟨i.val, by omega⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem raw_spacing : ∀ i j : Fin 13, i ≠ j → 200 ≤ rawSq i j := by
  decide +kernel

/- In Table `tab:exception`, neither P nor Q is at squared distance two
from any of the twelve vertices. -/
set_option maxRecDepth 4096 in
theorem raw_no_opposite : ∀ i j : Fin 12, 10 ≤ i.val →
    rawSq i.castSucc j.castSucc ≠ 400 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem raw_ten : rawCount tenIndex = 30 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem raw_twelve : rawCount (Fin.castSucc : Fin 12 → Fin 13) = 50 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem raw_thirteen : rawCount (id : Fin 13 → Fin 13) = 57 := by decide +kernel

#print axioms raw_spacing
#print axioms raw_no_opposite
#print axioms raw_ten
#print axioms raw_twelve
#print axioms raw_thirteen

end ContactProofs.PaperA
