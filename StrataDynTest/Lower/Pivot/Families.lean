/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDynTest.Lower.ToyCore
meta import StrataDynTest.Lower.ToyCore
meta import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# Families of modules that grow, and what converting one costs

Modules over `CoreToy` of a size `n`, or of two sizes, each written to exercise one way that
conversion work can grow faster than its input and output.  `LinearTest.lean` gates the
conversion on them.  `cost` measures one conversion: Core's size, that of the parameters its
functions declare and its helpers' calls pass, and the heartbeats of `Lower.emitWith` (elaboration, match and fold, with Core's
checker aside).

* `diamonds`: a `requires` clause that is a chain of diamonds.  Each diamond branches on a test
  of the value; one arm reads it by a guarded selector and the other passes a parameter; they
  meet at a join.  In the `branching` family the join branches again, so each diamond has two
  predecessors.
* `joinChain`: a chain of joins, each taking the value the previous one computed on either arm.
* `longBlock`: one block of `n` assertions.
* `captures`: a quantifier whose body reads `n` values of the function's block.
* `transit`: a clause whose entry makes `w` values and jumps through `m` blocks to the last, which
  reads them all.  In `transitBinding`, each hop also binds a value and passes it on.
* `conjunction`: a clause that tests each of `w` parameters in turn.
* `guards`: a clause that tests a value, then reads it by a guarded selector, `n` times in
  sequence, each guard decided by the tests on its path.
* `sharedJoin`: a clause whose two arms meet at a join that reads `w` values of its entry.  Its
  helper takes them all, so Core grows with `w`.
* `nested`: binders `d` deep whose innermost body reads `w` values of the function's block.
* `elided`: a chain of `m` diamonds whose joins read nothing and jump on, the last block reading
  `w` values of the clause's entry.
* `repeated`: a clause whose `k`th value adds the `(k-1)`th to itself, each read twice.
* `barriers`: a body that reads the global `count`, writes it and reads it again, `n` times.
-/

namespace Strata.Dyn.Families

open Strata.Dyn.ToyCore Strata.Dyn.LowerTest

public section

/-- The text of `f k` for each `k < n`, in order. -/
def lines (n : Nat) (f : Nat → String) : String := String.join ((List.range n).map f)

/-- A chain of `n` diamonds in the `requires` clause of `f`, which `main` raises by its call. -/
def diamonds (branching : Bool) (n : Nat) : String :=
  let next (k : Nat) : String := if branching then s!"
        branch(%c.{k}) ^d{k}.again() ^d{k}.gate()
      d{k}.again():
        jump ^d{k + 1}.top()
      d{k}.gate():
        branch(%g.{k}) ^d{k + 1}.top() ^no.0()" else s!"
        branch(%g.{k}) ^d{k + 1}.top() ^no.0()"
  let diamond (k : Nat) : String := s!"
      d{k}.top():
        %c.{k} : base.Bool = core.isInteger(%v.0)
        %t.{k} : base.Int = core.add(%n.0, {k})
        %s.{k} : base.Int = core.add(%n.0, {k + 1})
        branch(%c.{k}) ^d{k}.check() ^d{k}.skip()
      d{k}.check():
        %i.{k} : base.Int = core.getInteger_value(%v.0)
        jump ^d{k}.join(%i.{k})
      d{k}.skip():
        jump ^d{k}.join(%n.0)
      d{k}.join(%j.{k} : base.Int):
        %u.{k} : base.Int = core.add(%j.{k}, %t.{k})
        %w.{k} : base.Int = core.add(%j.{k}, %s.{k})
        %g.{k} : base.Bool = core.lt(%u.{k}, %w.{k}){next k}"
  s!"module toy \{
  func @toy.f(%v.0 : core.Value, %n.0 : base.Int) -> base.Int
    requires \"a chain of {n} diamonds\" \{{lines n diamond}
      d{n}.top():
        ret(true){if n == 0 then "" else "
      no.0():
        ret(false)"}
    } \{
    entry.0(%v.0 : core.Value, %n.0 : base.Int):
      ret(%n.0)
  }
  func @toy.main(%v.1 : core.Value, %n.1 : base.Int) -> base.Int \{
    entry.0(%v.1 : core.Value, %n.1 : base.Int):
      %r.1 : base.Int = base.callCode[[core.Value, base.Int], base.Int](@toy.f, %v.1, %n.1)
      ret(%r.1)
  }
}"

/-- A `requires` clause whose `k`th join takes, on either arm, the value the `(k-1)`th computed. -/
def joinChain (n : Nat) : String :=
  let link (k : Nat) := s!"      d{k}.top(%y.{k} : base.Int):
        %c.{k} : base.Bool = core.lt(%y.{k}, {k})
        branch(%c.{k}) ^d{k}.up() ^d{k}.down()
      d{k}.up():
        %p.{k} : base.Int = core.add(%y.{k}, 1)
        jump ^d{k + 1}.top(%p.{k})
      d{k}.down():
        %q.{k} : base.Int = core.sub(%y.{k}, 1)
        jump ^d{k + 1}.top(%q.{k})
"
  s!"module toy \{
  func @toy.f(%x.0 : base.Int) -> base.Int
    requires \"a chain of {n} joins\" \{
      pre.0():
        jump ^d0.top(%x.0)
{lines n link}      d{n}.top(%y.{n} : base.Int):
        %ok.0 : base.Bool = core.ge(%y.{n}, %x.0)
        ret(%ok.0)
    } \{
    entry.0(%x.0 : base.Int):
      ret(%x.0)
  }
}"

/-- `f b` asserts `b` `n` times, then returns it. -/
def longBlock (n : Nat) : String :=
  s!"module toy \{
  func @toy.f(%b.0 : base.Bool) -> base.Bool \{
    entry.0(%b.0 : base.Bool):
{lines n fun k => s!"      %u.{k} : base.Unit = core.assertFault(%b.0)\n"}      ret(%b.0)
  }
}"

/-- `f x` makes `n` values of `x`, then asks whether every integer `i` is below their sum plus
`i`, by a quantifier whose body reads every one of them. -/
def captures (n : Nat) : String :=
  s!"module toy \{
  func @toy.f(%x.0 : base.Int) -> base.Bool \{
    entry.0(%x.0 : base.Int):
{lines n fun k => s!"      %x.{k + 1} : base.Int = core.add(%x.0, {k})\n"}      %q.0 : base.Bool = core.forallInt \{
          body.0(%i.0 : base.Int):
            %a.0 : base.Int = core.add(%i.0, 0)
{lines n fun k => s!"            %a.{k + 1} : base.Int = core.add(%a.{k}, %x.{k + 1})\n"}            %ok.0 : base.Bool = core.le(%i.0, %a.{n})
            ret(%ok.0)
        }
      ret(%q.0)
  }
}"

/-- The `w` values of `x` a clause's entry makes, at the indentation of a clause's block. -/
def made (w : Nat) : String := lines w fun k => s!"        %v.{k} : base.Int = core.add(%x.0, {k})\n"

/-- The sum of the `w` values `made` makes, tested against `0`, returned, at a clause's block. -/
def summed (w : Nat) (start : String := "%x.0") : String :=
  s!"        %s.0 : base.Int = core.add({start}, 0)
{lines w fun k => s!"        %s.{k + 1} : base.Int = core.add(%s.{k}, %v.{k})\n"}        %ok.0 : base.Bool = core.ge(%s.{w}, 0)
        ret(%ok.0)
"

/-- A function of `x` whose `requires` clause is `clause`. -/
def withClause (clause : String) : String :=
  s!"module toy \{
  func @toy.f(%x.0 : base.Int) -> base.Int
    requires \{
{clause}    } \{
    entry.0(%x.0 : base.Int):
      ret(%x.0)
  }
}"

/-- A clause whose entry makes `w` values, jumps through `m` blocks, and whose last block reads
them all. -/
def transit (m w : Nat) : String := withClause s!"      pre.0():
{made w}        jump ^h.0()
{lines m fun k => s!"      h.{k}():\n        jump ^h.{k + 1}()\n"}      h.{m}():
{summed w}"

/-- `transit`, each hop binding a value and passing it to the next as its parameter. -/
def transitBinding (m w : Nat) : String := withClause s!"      pre.0():
{made w}        jump ^h.0(%x.0)
{lines m fun k => s!"      h.{k}(%y.{k} : base.Int):
        %z.{k} : base.Int = core.add(%y.{k}, 1)
        jump ^h.{k + 1}(%z.{k})
"}      h.{m}(%y.{m} : base.Int):
{summed w s!"%y.{m}"}"

/-- The block a clause's failed tests go to, if it has any of its `n`. -/
def noBlock (n : Nat) : String := if n == 0 then "" else "
      no.0():
        ret(false)"

/-- A clause testing each of `w` parameters in turn. -/
def conjunction (w : Nat) : String :=
  let params := ", ".intercalate ((List.range w).map fun k => s!"%p.{k} : base.Int")
  s!"module toy \{
  func @toy.f({params}) -> base.Int
    requires \"every one is not negative\" \{
{lines w fun k => s!"      t.{k}():
        %g.{k} : base.Bool = core.ge(%p.{k}, 0)
        branch(%g.{k}) ^t.{k + 1}() ^no.0()
"}      t.{w}():
        ret(true){noBlock w}
    } \{
    entry.0({params}):
      ret(0)
  }
}"

/-- A clause that tests a value `n` times, each time reading it by a guarded selector after the
test, decided by the tests on the path. -/
def guards (n : Nat) : String :=
  s!"module toy \{
  func @toy.f(%v.0 : core.Value) -> base.Int
    requires \"an integer, {n} times\" \{
{lines n fun k => s!"      g.{k}():
        %t.{k} : base.Bool = core.isInteger(%v.0)
        branch(%t.{k}) ^a.{k}() ^no.0()
      a.{k}():
        %x.{k} : base.Int = core.getInteger_value(%v.0)
        %b.{k} : base.Bool = core.ge(%x.{k}, {k})
        branch(%b.{k}) ^g.{k + 1}() ^no.0()
"}      g.{n}():
        ret(true){noBlock n}
    } \{
    entry.0(%v.0 : core.Value):
      ret(0)
  }
}"

/-- A clause whose two arms meet at a join that reads `w` values of the clause's entry. -/
def sharedJoin (w : Nat) : String := withClause s!"      pre.0():
{made w}        %c.0 : base.Bool = core.lt(%x.0, 0)
        branch(%c.0) ^a.0() ^b.0()
      a.0():
        jump ^j.0()
      b.0():
        jump ^j.0()
      j.0():
{summed w}"

/-- Binders `d` deep whose innermost body reads `w` values of the function's block. -/
def nested (d w : Nat) : String :=
  let rec open_ : Nat → String
    | 0 => s!"            %a.0 : base.Int = core.add(%i.{d - 1}, 0)
{lines w fun k => s!"            %a.{k + 1} : base.Int = core.add(%a.{k}, %x.{k + 1})\n"}            %ok.0 : base.Bool = core.le(%i.0, %a.{w})
            ret(%ok.0)
"
    | k + 1 => s!"            %q.{d - k - 1} : base.Bool = core.forallInt \{
              b{d - k - 1}.0(%i.{d - k - 1} : base.Int):
{open_ k}            }
            ret(%q.{d - k - 1})
"
  s!"module toy \{
  func @toy.f(%x.0 : base.Int) -> base.Bool \{
    entry.0(%x.0 : base.Int):
{lines w fun k => s!"      %x.{k + 1} : base.Int = core.add(%x.0, {k})\n"}      %q.0 : base.Bool = core.forallInt \{
          b0.0(%i.0 : base.Int):
{open_ (d - 1)}        }
      ret(%q.0)
  }
}"

/-- A clause of `m` diamonds whose joins read nothing and jump on, the last block reading the `w`
values of the clause's entry. -/
def elided (m w : Nat) : String := withClause s!"      pre.0():
{made w}        jump ^d.0()
{lines m fun k => s!"      d.{k}():
        %c.{k} : base.Bool = core.lt(%x.0, {k})
        branch(%c.{k}) ^a.{k}() ^b.{k}()
      a.{k}():
        jump ^j.{k}()
      b.{k}():
        jump ^j.{k}()
      j.{k}():
        jump ^d.{k + 1}()
"}      d.{m}():
{summed w}"

/-- A `requires` clause whose `k`th value is the `(k-1)`th added to itself. -/
def repeated (n : Nat) : String := withClause s!"      pre.0():
        %y.0 : base.Int = core.add(%x.0, 0)
{lines n fun k => s!"        %y.{k + 1} : base.Int = core.add(%y.{k}, %y.{k})\n"}        %ok.0 : base.Bool = core.le(%y.0, %y.{n})
        ret(%ok.0)
"

/-- `f x` adds `x` to the global `count` `n` times, reading it before and after each write, and
returns the difference of its last two reads. -/
def barriers (n : Nat) : String :=
  s!"module toy \{
  func @toy.f(%x.0 : base.Int) -> base.Int \{
    entry.0(%x.0 : base.Int):
{lines n fun k => s!"      %r.{k} : base.Int = core.varGet_count
      %s.{k} : base.Int = core.add(%r.{k}, %x.0)
      %u.{k} : base.Unit = core.varSet_count(%s.{k})
"}      %r.{n} : base.Int = core.varGet_count
      %d.0 : base.Int = core.sub(%r.{n}, %r.{n - 1})
      ret(%d.0)
  }
}"

/-- The head of an application and its arguments, in order. -/
def spine : Core.Expression.Expr → Core.Expression.Expr × List Core.Expression.Expr
  | .app _ f a => let (h, as) := spine f; (h, as ++ [a])
  | e => (e, [])

/-- A helper's name as its base and its projection, the part after the last `$`. -/
def helperParts (name : String) : String × String :=
  match (name.splitOn "$").reverse with
  | p :: rest => ("$".intercalate rest.reverse, p)
  | [] => (name, "")

/-- Every application of a function of `helpers` in `e`, at any depth, as its base, its projection
and its arguments. -/
partial def helperCalls (helpers : Std.HashSet String) (e : Core.Expression.Expr) :
    List (String × String × List Core.Expression.Expr) :=
  match e with
  | .app .. =>
    let (h, args) := spine e
    let inner := args.flatMap (helperCalls helpers)
    match h with
    | .op _ o _ =>
      if helpers.contains o.name then
        let (b, p) := helperParts o.name
        (b, p, args) :: inner
      else inner
    | _ => helperCalls helpers h ++ inner
  | .abs _ _ _ b => helperCalls helpers b
  | .quant _ _ _ _ t b => helperCalls helpers t ++ helperCalls helpers b
  | .ite _ c t f => helperCalls helpers c ++ helperCalls helpers t ++ helperCalls helpers f
  | .eq _ a b => helperCalls helpers a ++ helperCalls helpers b
  | _ => []

/-- The program's functions' names, each function's body by its name, and each clause by its
label. -/
def placed (p : Core.Program) :
    Std.HashSet String × List (String × Core.Expression.Expr) × List (String × Core.Expression.Expr) :=
  let fns := p.decls.filterMap fun
    | .func fn _ => some fn
    | _ => none
  (.ofList (fns.map (·.name.name)), fns.filterMap (fun fn => fn.body.map (fn.name.name, ·)),
    p.decls.flatMap fun
      | .proc p _ => (p.spec.preconditions ++ p.spec.postconditions).map fun (l, ch) => (l, ch.expr)
      | _ => [])

/-- What converting a module cost: Core's bytes, the bytes of the parameters its functions declare
and of the arguments its helpers' calls pass (in functions' bodies and clauses), and the
heartbeats. -/
structure Cost where
  bytes : Nat
  params : Nat
  beats : Nat

/-- The stage of the module `text`, or why not. -/
def stageOf (text : String) : IO (Lower.Stage CoreToy.env Info (DemotedUnder Core.keepsRegions)) := do
  let m ← match ← read text with
    | .ok m => pure m
    | .error e => throw (.userError s!"does not read: {e}")
  if h : DemotedUnder Core.keepsRegions m.raw then return Lower.Stage.first m h
  else throw (.userError "not demoted")

/-- What converting the module `text` costs (`Cost`), the heartbeats `Lower.emitWith`'s; or why it
is refused. -/
def cost (text : String) : IO Cost := do
  let s ← stageOf text
  let h₀ ← IO.getNumHeartbeats
  let emitted ← IO.lazyPure fun _ =>
    Lower.emitWith s true (fun _ => false) (fun _ => .empty) (fun _ => .source) (.source s)
  let h₁ ← IO.getNumHeartbeats
  match emitted with
  | .ok c =>
    let (helpers, bodies, clauses) := placed c.program
    let declared := c.program.decls.foldl (init := 0) fun n d => match d with
      | .func fn _ => fn.inputs.foldl (fun n (x, _) => n + x.name.length) n
      | _ => n
    let params := (bodies ++ clauses).foldl (init := declared) fun n (_, e) =>
      (helperCalls helpers e).foldl (fun n (_, _, args) => args.foldl (fun n a => n + (toString (Std.format a)).length) n) n
    return { bytes := (toString c.program).length, params, beats := h₁ - h₀ }
  | .error e => throw (.userError s!"refused: {e}")

end

end Strata.Dyn.Families
