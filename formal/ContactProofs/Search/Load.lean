/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Run

/-! # Reading certificates

The commands below turn text into terms. Nothing here is trusted: the kernel checks the
theorems that `checked` adds. -/

open Lean Elab Command
namespace ContactProofs.Search

theorem of_rec {b : Bool} (h : @Bool.rec (fun _ => Prop) False True b) : b = true := by
  cases b
  · exact h.elim
  · rfl

/-- `checked t : b` adds the theorem `t : b = true`; the kernel evaluates `b`. -/
elab "checked " t:ident " : " b:ident : command => do
  let c ← liftCoreM <| realizeGlobalConstNoOverload b
  let name := (← getCurrNamespace) ++ t.getId
  liftCoreM <| addDecl <| .thmDecl {
    name, levelParams := []
    type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (mkConst c) (mkConst ``true)
    value := mkApp2 (mkConst ``of_rec) (mkConst c) (mkConst ``True.intro) }

private def hexDigit (c : Char) : Nat :=
  if c.isDigit then c.toNat - 48 else c.toNat - 87

/-- The numbers in a text, written with base 16 digits and separated by white space. -/
def numbers (s : String) : Array Nat := Id.run do
  let mut out := #[]
  let mut cur := 0
  let mut inside := false
  for c in s.toList do
    if c.isWhitespace then
      if inside then out := out.push cur
      cur := 0
      inside := false
    else
      cur := cur * 16 + hexDigit c
      inside := true
  if inside then out := out.push cur
  return out

private def lit (n : Nat) : Expr := .lit (.natVal n)

private partial def treeExpr (l : Array Nat) : Expr :=
  if l.size ≤ 1 then mkApp (mkConst ``Tree.leaf) (lit (l.getD 0 0))
  else Id.run do
    let mut a := #[]
    let mut b := #[]
    for h : i in [0:l.size] do
      if i % 2 == 0 then a := a.push l[i] else b := b.push l[i]
    return mkApp2 (mkConst ``Tree.node) (treeExpr a) (treeExpr b)

private def listExpr (t : Expr) (l : Array Expr) : Expr :=
  l.foldr (fun a b => mkApp3 (mkConst ``List.cons [0]) t a b) (mkApp (mkConst ``List.nil [0]) t)

private def define (t : Ident) (type value : Expr) : CommandElabM Unit := do
  let name := (← getCurrNamespace) ++ t.getId
  liftCoreM <| addDecl <| .defnDecl {
    name, levelParams := [], type, value, hints := .abbrev, safety := .safe }

/-- `table t "…"` defines the tree with the numbers as entries. -/
elab "table " t:ident s:str : command =>
  define t (mkConst ``Tree) (treeExpr (numbers s.getString))

private def readNodes (l : Array Nat) : Array Expr := Id.run do
  let mut out := #[]
  let mut p := 0
  while p < l.size do
    let mut parts := #[]
    for (c,w) in [(``Cert,6),(``Hit,3),(``Move,3)] do
      let k := l.getD p 0
      p := p + 1
      let mut es := #[]
      for _ in [0:k] do
        es := es.push (mkAppN (mkConst (c ++ `mk)) ((l.extract p (p+w)).map lit))
        p := p + w
      parts := parts.push (listExpr (mkConst c) es)
    out := out.push (mkAppN (mkConst ``Node.mk) parts)
  return out

/-- `nodes t "…"` defines a list of certificates of graphs. -/
elab "nodes " t:ident s:str : command =>
  define t (mkApp (mkConst ``List [0]) (mkConst ``Node))
    (listExpr (mkConst ``Node) (readNodes (numbers s.getString)))

end ContactProofs.Search
