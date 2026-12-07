/-
Copyright (c) 2026 NumLeanAD contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean

@[expose] public section

namespace NumLeanAD

open Lean Parser.Term

/-- Variant of let binding for product pattern that does not desugar into match but into
bunch of other let bindings and projections.

For examples
```
let' (x,y) := v;
b
```
expands into
```
let p := v
let x := p.1
let y := p.2
b
```
-/
syntax (name:=let'_syntax) withPosition("let'" "(" ident,* ")" ":=" term) optSemicolon(term) : term

@[inherit_doc let'_syntax]
macro_rules (kind :=let'_syntax)
| `(let' ($x,$y) := $v
    $b) =>
  `(let x := $v
    let $x := x.1
    let $y := x.2
    $b)
| `(let' ($x,$y) := $v; $b) =>
  `(let x := $v
    let $x := x.1
    let $y := x.2
    $b)

| `(let' ($x,$y,$z) := $v
    $b) =>
  `(let x := $v
    let $x := Prod.fst x
    let $y := Prod.fst (Prod.snd x)
    let $z := Prod.snd (Prod.snd x)
    $b)
| `(let' ($x,$y,$z) := $v; $b) =>
  `(let x := $v
    let $x := Prod.fst x
    let $y := Prod.fst (Prod.snd x)
    let $z := Prod.snd (Prod.snd x)
    $b)

end NumLeanAD
