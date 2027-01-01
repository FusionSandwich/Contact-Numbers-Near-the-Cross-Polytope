/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
/-! Exact integer tests for the coordinate files. This module needs only the prelude.
The first root is distinguished. Other roots may occur in pure square terms. -/

namespace ContactProofs.Values.Cert

abbrev Row := List (Int × Int)

structure Data where
  roots : List Nat
  den : Nat
  points : List Row

/-- Numerator of a squared distance in the basis 1, √r.
Reject an unsupported mixed term or inconsistent row lengths. -/
def sq (r : Nat) : List Nat → Row → Row → Option (Int × Int)
  | [], [], [] => some (0, 0)
  | t :: ts, (a,b) :: xs, (c,e) :: ys =>
    let u := a - c
    let v := b - e
    if t = r ∨ u * v = 0 then
      match sq r ts xs ys with
      | none => none
      | some (A,B) => some (u*u + t*v*v + A, 2*u*v + B)
    else none
  | _, _, _ => none

/-- Test the sign of A+B√r. Return one for a contact, zero for positive
clearance, and no value for overlap. Squaring also handles square r. -/
def signTest (r : Nat) (A B : Int) : Option Nat :=
  let a := A*A
  let b := B*B*r
  if B < 0 then
    if A < 0 ∨ a < b then none else if a = b then some 1 else some 0
  else if A > 0 then some 0
  else if b < a then none else if a = b then some 1 else some 0

def pair (c : Data) (x y : Row) : Option Nat :=
  let r := c.roots.headD 0
  match sq r c.roots x y with
  | none => none
  | some (A,B) => signTest r (A - (c.den : Int) * c.den) B

def rowCount (c : Data) (x : Row) : List Row → Option Nat
  | [] => some 0
  | y :: ys => do
    let k ← pair c x y
    let l ← rowCount c x ys
    return k + l

def count (c : Data) : List Row → Option Nat
  | [] => some 0
  | x :: xs => do
    let k ← rowCount c x xs
    let l ← count c xs
    return k + l

def check (c : Data) (d n m : Nat) : Bool :=
  decide (0 < c.den ∧ c.roots.length = d ∧ c.points.length = n ∧ count c c.points = some m)

end ContactProofs.Values.Cert
