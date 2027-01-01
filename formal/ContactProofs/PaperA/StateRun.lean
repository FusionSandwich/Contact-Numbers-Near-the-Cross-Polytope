/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.StateCheck
import ContactProofs.Enum.Fast

/-! # Reading the table

The entries of a table are digits of numerals. The command `verified` leaves the evaluation of
a check to the kernel. -/

namespace ContactProofs.PaperA.Table

def mk (r w n p b s : ℕ) : Tab where
  W M c k := Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight w (256*((M-3)*128+c)))
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (8*(k-r))) 255
  N m c := Nat.land (Nat.shiftRight n (8*((m-3)*128+c))) 255
  P M := Nat.land (Nat.shiftRight p (8*M)) 255
  B M k := Nat.land (Nat.shiftRight b (16*((M-4)*32+(k-r)))) 65535
  S M k := Nat.land (Nat.shiftRight s (16*((M-4)*32+(k-r)))) 65535

theorem six {P : ℕ → Prop} (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) :
    ∀ M, 3 ≤ M → M ≤ 8 → P M := by
  intro M h1 h2
  have : M = 3 ∨ M = 4 ∨ M = 5 ∨ M = 6 ∨ M = 7 ∨ M = 8 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

open Lean Elab Command in
/-- `verified t : b` adds the theorem `t : b = true`, checked by evaluation in the kernel. -/
elab "verified " t:ident " : " b:term : command => do
  let e ← liftTermElabM do
    let e ← Term.elabTermEnsuringType b (mkConst ``Bool)
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  let name := (← getCurrNamespace) ++ t.getId
  liftCoreM <| addDecl <| .thmDecl {
    name, levelParams := []
    type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) e (mkConst ``true)
    value := mkApp2 (mkConst ``Enum.Fast.of_rec) e (mkConst ``True.intro) }

end ContactProofs.PaperA.Table
