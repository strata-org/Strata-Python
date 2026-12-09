# Dyn

Dyn is a typed intermediate representation for programs, defined in Lean. A front end
translates a source language into Dyn, and analyses and interpreters work on Dyn
rather than on the source language. This document is a self-contained reference for Dyn
itself. §4 shows how a language gives its programs a semantics that runs them, §5 how to
reason about those runs, §6 how Dyn's types are translated to Core, §7 how datatype cases
become ordinary control flow, §8 how block parameters become cells for a target whose
blocks take none, and §9 how a module in Core's form becomes a Core program that runs and is
verified.
[Python to Dyn](./PythonToDyn.md) describes how Python is translated into it.

## 1. Overview

Dyn separates the vocabulary a language provides from the programs written in it:

* An **environment** declares the vocabulary: types and instructions. A type is either
  primitive, such as `Int`, or a datatype with constructors, such as `Except`. An
  instruction declaration gives an operation's name and signature, such as an `add` that
  takes two values and returns a value. Apart from constants, every instruction a program
  uses is declared in its environment. Primitive types, datatypes and instructions may have
  type parameters, each ranging over types or over lists of types, such as the argument types
  of a function type `Fn [Int, Bool] Int`. A list may splice in list parameters' elements:
  `[*as, Int]`. The DSL that writes environments accepts at most one splice in a literal, at any
  position, as in `[Int, *as, Bool]`, so that inference from a result type has one answer. An
  instruction's variadic operands are any
  number of one type, or one per element of a list, and a successor's payload may likewise
  pass one value per element of a list; a constructor's fields, a region's parameters and a
  block's parameters are one value each. An application passes an argument
  of its parameter's kind for each type parameter.
* A **program** is a module of functions written against one environment. A module may also
  have ghosts, cells that only contracts can name (**Ghost state**, below). A function is a
  set of blocks, or, if it is extern, a signature and a contract only. A block takes
  parameters, runs a sequence of instructions, and ends with a terminal instruction, such as a
  jump to another block or a return. Each value is defined once and has a type from the
  environment. An instruction's signature may declare *successors*, each with a payload. An
  application fills each with a *target*: a block and a prefix of its arguments, to which the
  instruction passes the payload after them.

Environments are built in layers. The **base environment** declares what every language
needs, and a language's environment refines the base by adding its own types and
instructions. For example, Python's environment adds a value type and the Python
operations. We have a general notion of refinement for environments, **environment
refinement**, that captures extending environments with new operations as well as replacing
abstract types with more precise definitions (such as inductive types). It is unrelated to the
trace refinement of programs (§5, "Trace refinement").

We write `t ≤ s`, or `t ≼ s` for the class that instance search uses, when `s` refines `t`:

* **Types:** every type of `t` is a type of `s`, with the same parameters. An abstract type of
  `t` may be a datatype in `s`.
* **Datatypes:** every datatype of `t` is the same datatype in `s`.
* **Instructions:** every instruction of `t` is an instruction of `s` with the same signature,
  its effect included. An ordinary instruction of `t` may be a constructor or a case
  instruction in `s`.
* **Annotations:** `≤` requires each annotation of `t` to equal that of its refinement in `s`.
  `Env.LeBy R` relates them by `R` instead.

`s` may declare more than `t`. Environment refinement ignores positions: the same declarations
in another order refine each other.

Environments and programs come with a well-formedness check. A well-formed environment is one
whose type references all resolve to earlier declarations. A well-formed program uses only
instructions its environment declares, at their declared types, and passes each block the
arguments it expects. Lean's types guarantee that every reference to a type or instruction
resolves; a checker decides the rest. A function and a ghost are each checked on their own, and
a module is checked from them: their names are distinct, every reference to a function names one
of them, at its code type, and every reference to a ghost names one of them, at the type of its
cell. A function's code type is `base.Fn as r`, with `as` its
parameters' types and `r` its return type, and `base.callCode` calls through a value of that
type. A `Module.Raw` is a module as built, which may not be well formed; it still
prints, in full, for diagnostics. A `Module` is one with its proof of well-formedness, and is
the same data at run time.

**Scoping.** In an SSA function, block A *dominates* block B when every path from the entry
to B passes through A. The *immediate dominator* of B is the closest block that dominates
it, and the immediate dominators form the *dominator tree*. A value may be used only where
its definition dominates the use. Dyn refines dominance to points within a block: a
block's parameters are in scope from its start, and an instruction's result is in scope
after that instruction. A transfer to one of an instruction's successors, such as an
exception edge, leaves from just before the instruction, so a handler cannot see the result
of the instruction that raised.

The IR stores no dominance information. A well-formed function has every block reachable from
its body's entry, and for each body *some* legal tree puts every use in scope. A tree gives
each block other than the entry a parent, a point of the body: another block after some of its
instructions. It is legal when every chain of parents reaches the entry and every transfer into
a block leaves from the block's parent or a point below it in the tree. The rule names no
algorithm. The checker computes the immediate-dominator tree and checks the uses against it.
That tree is proved legal and, when every block is reachable, exact: a point's ancestors in it
are exactly its dominators. So the check accepts exactly the functions that some legal tree
scopes, and these are exactly the dominance-correct ones. The builder drops the blocks the
entry cannot reach, so a producer leaves dominance to the checker. When a function it reads is
not well formed for these reasons, the reader names each unreachable block, and each use out of
scope with a path from the entry that reaches it without passing its definition. It does the same
for each contract region (**Contracts**, below), which is scoped as a body of its own.

**Regions.** An instruction may own nested bodies, called regions, as in MLIR. A region is a
list of blocks, the first its entry, whose parameters are the region's arguments. A transfer
inside a region names a block of the same region or the region's exit, so control leaves a
region only through its exit, back to the instruction that owns it. A region's blocks have
trees of their own, rooted at its entry. Values in scope at the owning instruction
are visible inside the region, and values defined inside are local to it. An `if` whose
branches are regions:

```
%r.0 : base.Int = demo.if[base.Int](%c.0) {
  then.0():
    ret(%x.0)
} {
  else.0():
    ret(%y.0)
}
```

**Effects.** Every instruction declaration has an effect, an upper bound on what the operation
itself may do, its regions aside. From the least to the most:

* `pure`: it reads no mutable state. It may allocate, as `py.mkTuple` does: allocating a new
  object is not a change of state. So `pure` doesn't make an unused result removable: removing a
  `base.refNew` could renumber the cells made after it (§3).
* `reads`: it may read mutable state, as `base.refGet` does.
* `calls`: it may call code that the IR does not show, such as a user-defined method (a Python
  `__eq__` or a JavaScript getter), and that code may read or change any state it can reach. The
  operation changes state only inside its calls; its own updates change none, except inside a call
  bracket, where a built-in that runs user code counts as a call (§4). Which functions it
  calls is part of its rule's meaning, checked by conformance (the verdict files of §5), not
  bounded by its effect.
* `writes`: the operation itself may change state, as `base.refSet` does.

The DSL writes the effect before `insn`, and before `terminal`: `pure insn mkTuple …`,
`reads insn refGet …`, `pure terminal insn jump`. Without one, an instruction is `writes`, so an
operation that nobody marked is never accepted in a contract. A datatype's constructors and its
case instruction are `pure`. Environment refinement compares effects, so an ordinary instruction
that an environment refinement turns into a constructor must be declared `pure`.

**Failures.** An operation that may fail, such as a division, declares a successor for the
failure, such as an `err` successor. A *failure successor* is a successor of an instruction, as
opposed to a terminator. A region *may propagate* when its owner is an instruction that declares
a failure successor, and that declares the region's result type as a `base.Except`, before its
type arguments are put in. The checker trusts every environment to follow this rule for each
operation that is not declared `writes`, since only those may appear in a contract: the
operation reports a failure only through a failure successor, never as an `error` value that it
returns. When a region that may propagate returns `error`, its owner transfers to one of its
failure successors; it never uses the error as a value, and never passes it to another region.

**Contracts.** A function may have a contract: what a caller must establish before a call,
and what the function establishes when it returns. A `requires` or `ensures` clause is a
region that returns a `base.Bool`. A `requires` clause takes no arguments, and an `ensures`
clause takes the function's result. Such a clause sees only the function's parameters and its
own values, and the body sees none of the clause's. A `requires` clause is evaluated in the
state at the call, and an `ensures` clause in the state at return, where `base.old` reads the
state at the call (**`old` in `ensures` clauses**, below):

* A `requires` clause is a condition that the caller establishes at each call.
* An `ensures` clause is a promise that holds at every exit of a defined function.
* A `free ensures` clause is assumed after every call and never checked: it is trusted.

A clause may carry a message, which names it in diagnostics:
`requires "x is non-negative" {`. For a `free` clause, the message also says where the trust
comes from, such as "admitted postcondition of 'f'". A clause must not change state. The
checker rejects every instruction or terminator in a contract region (a clause, a frame region,
or a region nested in one at any depth) that applies an operation declared `writes`, and does the
same in a loop invariant (**Loop invariants**, below). So a clause
cannot call a function: `base.callCode` is `writes`. A `reads` or `writes` clause is a frame: a
set of locations that the function may read or change (**Frames**, below). A function without a
contract has no clauses, and its body's brace stays on the signature's line.

```
func @m.inc(%x.0 : base.Int) -> base.Int
  requires {
    pre.0():
      %ok.0 : base.Bool = demo.ge(%x.0, 0)
      ret(%ok.0)
  }
  ensures {
    post.0(%r.0 : base.Int):
      %ok.1 : base.Bool = demo.ge(%r.0, %x.0)
      ret(%ok.1)
  }
  reads()
  writes()
{
  entry.0(%x.0 : base.Int):
    %s.0 : base.Int = demo.add(%x.0, 1)
    ret(%s.0)
}
```

**Extern functions.** An extern function has a signature and a contract, and no body, such as a
library function whose code is not available. Its parameters get the first ids, 0, 1, …, in the
order they are declared. Its `requires` clauses are checked at calls, its `ensures` clauses must
all be `free`, and its frames are trusted. A defined function's `ensures` clauses are all
checked, and no `requires` clause is ever `free`. A `requires` clause is known to hold only at
the calls that the verified program makes. An extern may call a function value that it received
(a callback), and Dyn has no way to state what an extern calls, so nothing checks those
calls: a defined function whose code pointer reaches an extern may be entered without its
`requires` clauses holding. An extern's attributes are not printed, so facts belong to defined
functions. An extern prints as `extern func`, on one line when it has no contract:

```
extern func @m.f(%x.0 : base.Int) -> base.Int
  requires "x is non-negative" {
    pre.0():
      %ok.0 : base.Bool = demo.ge(%x.0, 0)
      ret(%ok.0)
  }
  free ensures "admitted postcondition of 'f'" {
    post.0(%r.0 : base.Int):
      %ok.1 : base.Bool = demo.ge(%r.0, 0)
      ret(%ok.1)
  }
```

**The trust base.** A module's trusted assumptions are its externs' signatures, `free ensures`
clauses and frames, and its ghosts' invariants and first values (**Ghost state**, below): nothing
checks that a value an extern returns has its return type, nor that a ghost's first value
satisfies its invariant. A `free ensures` clause can give the program a ghost's cell or the
object it holds; the program can then change them, and the ghost's invariant must still hold. A
consumer can list the trusted assumptions from the IR. The declarations of the module's
environment are trusted too: each operation's effect, and the rule in **Failures**, above. Like
any trusted assumption, a `free ensures` clause that is false makes every proof that relies on it
vacuous.

**What clauses mean.** A run of a module ignores its contracts (§4, "Running a module"): it
checks no clause and no frame, and skips every loop invariant. What follows is what contracts
mean to a verifier, as the contract semantics states it (§5, "What contracts mean"). A clause
denotes the `base.Bool` that its region returns where the region is well defined (below). The
clause *holds* when that value is true, and is *refuted* when it is false.

* The `requires` clauses are checked in order, in the state at the call. The call satisfies
  them when each holds. The first that does not hold decides: if it is not well defined or is
  refuted, the call fails there, and the failure is the caller's. A later clause matters only
  when the earlier ones held, so it may rely on them.
* A defined function's `ensures` clauses are checked in order at each exit, with the result, in
  calls that satisfied every `requires` clause. The first that does not hold decides: if it is
  not well defined or is refuted, the exit fails, and the failure is the function's. So a later
  clause may rely on the earlier ones. When every clause holds, the exit checks the function's
  `writes` frame (**Frames**, below). An `ensures` clause relies on the `requires` clauses as
  facts about the state at the call, not after it. For example, `requires len(xs) > 0` does not
  make `ensures xs[0] >= 0` well defined, since the call may empty `xs`.
* After a call, the caller relies on each `ensures` clause on its own: a checked one holds, and a
  free one holds or is not well defined. So a free clause that is not well defined assumes
  nothing, and does not keep a later one from being assumed: where free clause 0 is not well
  defined and free clause 1 is refuted, the call does not return that result. A free clause may
  rely on an earlier one only where that one is well defined.
* An `ensures` clause takes the function's result, of its return type. The core fixes no
  convention for exceptions. For Python, the result is a `base.Except(py.Value, py.Value)`, so a
  clause may state what holds when the function raises.
* A contract does not state whether a function terminates. An `ensures` clause holds at every
  exit, and a call may also not return.
* A region that is not unsupported (below) is *well defined* in a state when, run there, it
  terminates and returns the same value on every run, equal as values, not only up to what the
  runs allocate. It is not well defined when some run reaches `unreachable` or another failure
  that no failure successor takes, reaches an assumption that is false, does not terminate, or
  returns another value. An operation's meaning may assume something of its operands, such as
  that an index is in range. Where the assumption fails, the result is not defined, and a region
  that applies the operation there is not well defined. A consumer, such as a verifier, relies on
  nothing from a region that it cannot show well defined: it assumes nothing from it, and a check
  of it fails. This holds for every kind of contract region, so an ill-defined region can only
  lose information.
* An assumption in a region, such as a downcast, is part of the region's domain, as an
  operation's assumption about its operands is: where it is false the region is not well defined.
  So a checked clause fails there and a free one assumes nothing; a strict quantifier whose body
  is not well defined at some index is not well defined, while a tolerant one ignores that index;
  and a false assumption in a `base.old`'s region makes the region around it not well defined. In
  a body, an `assume` makes a path infeasible (§4); in a contract region it does not, so a
  contract never discharges a check by assuming what is false.
* A region is *unsupported*, whatever its other runs do, when some run of it reaches a semantic
  gap, allocates a cell, binds a closure's argument, makes a call (through `base.callCode` or a
  `calls` operation), havocs the state, writes a cell or changes the world: the contract semantics
  gives it no value. Where the first clause of a check that does not hold is unsupported, the run
  ends unsupported there, which counts as a failure, never as the clause holding. After a call,
  where an `ensures` clause or the frame is unsupported at some result, the caller's run ends
  unsupported at the call.

**Failures in contracts.** An operation that fails transfers to its failure successor. In
a `requires` clause or a checked `ensures` clause, a failure gives `false`. In a `free ensures`
clause, a failure gives `true`. So a failure never makes a checked clause hold, and never makes a
free clause assume anything. The value applies to the whole clause, never to a part of it, so a
negation cannot turn it around. For example, `requires not (len(x) > 5)` with `x = 3` is
`false`, not `true`: `x` is an int, so `len` raises. The checker makes the IR state these values:

* In a clause's own blocks, every failure successor goes to a *failure block* of the clause: a
  block whose instructions are only constants, and that ends in `unreachable` or in `ret` of the
  constant `false`, or `true` in a `free ensures` clause.
* In a frame region's own blocks (**Frames**, below), every failure successor goes to a block
  whose instructions are only constants and that ends in `unreachable`. A frame region has no
  failure value.
* In a region nested in a clause or a frame region, at any depth, every failure successor goes to
  a block whose instructions are only constants and that ends in `unreachable`, or, if the region
  may propagate, to a *propagating block*. The only instruction of a propagating block applies
  `base.error` to the block's last parameter, the failure received, and the block ends in `ret`
  of that instruction's result. So a nested region never turns a failure into a value, and the
  failure successor of the operation that owns the region carries the failure on to the clause.
  A generic `if [a] (&then &else : a)` used at an `Except` type returns the `error` as its
  value, and an operation whose region returns a `base.Except` but that declares no failure
  successor has nowhere to pass the failure on. So their regions may not propagate.
* Every block of a contract region, at any depth, ends in control flow: `ret`, `jump`,
  `branch`, `unreachable`, or a datatype's case instruction. So no terminal operation's
  successor carries a failure.
* The blocks of every contract region, at any depth, form an acyclic graph of transfers. A
  clause then terminates unless an operation in it does not.

A failure block is an ordinary block. Here, `demo.div` fails when its divisor is zero, and
`demo.attempt` runs its region and fails with the error that the region returns:

```
func @m.f(%x.0 : base.Int, %y.0 : base.Int) -> base.Int
  requires {
    pre.0():
      %ok.0 : base.Bool = demo.attempt ^fail.0() {
        body.0():
          %q.0 : base.Int = demo.div(%x.0, %y.0) ^propagate.0()
          %b.0 : base.Bool = demo.ge(%q.0, 0)
          %v.0 : base.Except(base.Int, base.Bool) = base.ok[base.Int, base.Bool](%b.0)
          ret(%v.0)
        propagate.0(%exc.0 : base.Int):
          %err.0 : base.Except(base.Int, base.Bool) = base.error[base.Int, base.Bool](%exc.0)
          ret(%err.0)
      }
      ret(%ok.0)
    fail.0(%e.0 : base.Int):
      ret(false)
  }
{
  entry.0(%x.0 : base.Int, %y.0 : base.Int):
    ret(%x.0)
}
```

**`old` in `ensures` clauses.** An `ensures` clause reads the state at the call with the base's
`reads insn old [e a] (&body : Except e a) (^err (exc : e)) : a`. `base.old` runs its region in
the state at the call. If the region returns `ok(v)`, the operation returns `v`. If it returns
`error(x)`, the operation transfers to `err` with `x`, so a failure in the region gives the
clause's failure value. An object that it returns is the same object, and reading it afterwards
reads the state at the exit. In the intended object semantics, a read, in the state at the call,
of an object allocated during the call is not well defined. For a cell, the contract semantics
agrees: a read of a cell that the state at the call does not hold fails. An `old` nested in an
`old` also runs in the state at the call. A parameter of an enclosing region, such as a
quantifier's binder, may hold a value of the state at the exit, such as an object that the call
allocated; an `old` that reads that object is then such a read. A value that the region uses from
outside it keeps its value, so the result of `base.old` is a value of the state at the call only
when its region uses no such parameter. In the intended object semantics, an object that the
region allocates is new at the exit too: it is none of the objects of the state at the exit, and
it holds there what the region gave it. The contract semantics gives such a region no value: an
allocation, a cell write or an update that changes the world, in a contract region or inside
`base.old`, is unsupported (**What clauses mean**). The checker asks two things of `base.old`:

* It appears only in an `ensures` clause or a loop invariant (**Loop invariants**, below), at any
  depth. The body outside its loop invariants, the `requires` clauses and the frame regions never
  apply it.
* Its region sees, from outside it, only the function's parameters, the constants of its clause or
  invariant, and the parameters of the regions that enclose it in its clause or invariant, such as
  a quantifier's binder. It never sees the
  parameter of the clause's own region, which is the result, nor any other value that the clause
  defines outside the `old` region. An `old` nested in an `old` may also use the values of the
  enclosing `old` region, which that region computes in the state at the call. So only the
  outermost `old` regions are checked.

The rules for contract regions apply to the region of `base.old`: it applies no operation declared
`writes`, and, since the region may propagate, a failure in it may go to a propagating block,
which passes it on to the `err` successor of `base.old`. Here, the result is at least the contents
of the cell `%c.0` at the call:

```
  ensures {
    post.0(%r.0 : base.Int):
      %o.0 : base.Int = base.old[base.Int, base.Int] ^fail.0() {
        old.0():
          %v.0 : base.Int = base.refGet[base.Int](%c.0)
          %w.0 : base.Except(base.Int, base.Int) = base.ok[base.Int, base.Int](%v.0)
          ret(%w.0)
      }
      %ok.0 : base.Bool = demo.ge(%r.0, %o.0)
      ret(%ok.0)
    fail.0(%e.0 : base.Int):
      ret(false)
  }
```

**Frames.** A `reads` or `writes` clause is a frame. It names a set of *locations*, the mutable
parts of the program state. The base declares `base.Loc`, the type of a set of locations, and
`pure insn cellLoc [a] (cell : Ref a) : Loc`, the contents of a cell. A language adds operations
that give its own locations, such as an object's attribute. A frame lists entries, and names the
union of their sets:

* A cell entry, such as `%c.0`, names a parameter of type `base.Ref`. It stands for the contents
  of that cell.
* A *frame region* takes no arguments and returns a `base.Loc`. Like a clause, it sees only the
  function's parameters and its own values.

Each frame region runs in the state at the call, after the `requires` clauses returned true, so
it may rely on them. Its set is fixed at the call. A frame means this:

* `writes W`: at every exit, each location that existed at the call and is outside `W` holds the
  value that it held at the call. For Python, raising is an exit too, since it returns an `error`.
  The function may write a location outside `W` and restore it. `writes()` changes nothing.
  Without a `writes` frame, the function may change any location.
* `reads R`: every read that the call makes of a location that existed at the call is a read of a
  location in `R`. A caller learns nothing from it. `reads()` reads nothing. Without a `reads`
  frame, the function may read any location.
* A frame never constrains the state that the call allocates.
* An extern's frames are trusted. A defined function's frames are claims about its body.
* A frame region is a contract region, so a consumer relies on nothing from one that it cannot
  show well defined (**What clauses mean**, above). At such a call, the frame states nothing: the
  call may read or change any location.

The checker asks these things of a frame:

* A cell entry names a parameter of type `base.Ref`, and no two cell entries name the same cell.
* A frame region takes no arguments and returns a `base.Loc`.
* A frame region sees only the function's parameters and its own values, and the body sees none
  of its values.
* The rules for contract regions apply to a frame region: it applies no operation declared
  `writes`, each failure in it goes to a block that ends in `unreachable` (**Failures in
  contracts**, above), its blocks end in control flow and form an acyclic graph, and it does not
  apply `base.old`.

A frame region prints in braces among the frame's entries. Here, `demo.nth` gives the cell at
position `%i.0` of `%cs.0`, and fails when `%i.0` is out of range. The function may change the
contents of `%c.0` and of that cell, and no other location that existed at the call. At a call
where `%i.0` is out of range, the frame region is not well defined, so that call may change any
location:

```
func @m.f(%c.0 : base.Ref(base.Int), %cs.0 : base.Sequence(base.Ref(base.Int)), %i.0 : base.Int) -> base.Int
  writes(%c.0, {
    loc.0():
      %n.0 : base.Ref(base.Int) = demo.nth(%cs.0, %i.0) ^fail.0()
      %l.0 : base.Loc = base.cellLoc[base.Int](%n.0)
      ret(%l.0)
    fail.0(%e.0 : base.Int):
      unreachable
  })
{
  entry.0(%c.0 : base.Ref(base.Int), %cs.0 : base.Sequence(base.Ref(base.Int)), %i.0 : base.Int):
    ret(%i.0)
}
```

**Ghost state.** A *ghost* is a cell of the module that only contracts can name. A ghost has a
name, the type of its contents, and, each if it has one, an *initializer* and an *invariant*. The
constant `ghost @m.g` is the ghost's cell, a `base.Ref` of its type, and a contract reads its
contents with `base.refGet`. A ghost means this:

* The initializers run once, before any function, in the order the ghosts are declared. An
  initializer takes no arguments and returns the ghost's first contents. A ghost without one
  starts with some value that satisfies its invariant.
* The invariant takes the ghost's contents and returns a `base.Bool`. It is trusted (**The trust
  base**, above). The invariant holds in every state. An invariant that reads state other than
  the ghost's contents, such as the entries of a mutable object that the ghost holds, is a trusted
  claim about every call that may change that state. The first value must satisfy the invariant;
  if it does not, the trust base contradicts itself.
* A ghost changes only at a call whose `writes` frame covers its cell, or that has no `writes`
  frame.
* A ghost may hold a mutable object, such as a Python dict. Its cell is then one location, and
  the object's entries are others: a frame names them separately.
* An initializer and an invariant are contract regions, so a consumer relies on nothing from one
  that it cannot show well defined (**What clauses mean**, above). The first value of a ghost
  whose initializer is not well defined is unknown, and an invariant that is not well defined in a
  state states nothing there.

The checker asks these things of ghosts:

* No two ghosts share a name, and no ghost has the name of a function of the module.
* Each `const ghost @m.g` names a ghost of the module, and the value it defines has type
  `base.Ref(T)`, with `T` that ghost's type.
* Only contract regions name ghosts: a function's body never does, at any depth, its loop
  invariants included. The regions of a ghost are contract regions.
* An initializer takes no arguments and returns the ghost's type. An invariant takes one argument
  of the ghost's type and returns a `base.Bool`. Each sees only its own values.
* An initializer names only the ghosts declared before its own. An invariant names no ghost: it
  receives the ghost's contents as its argument.
* The regions of a ghost refer to no function of the module, at any depth.
* The rules for contract regions apply to an initializer and an invariant: it applies no operation
  declared `writes`, each failure in it goes to a block that ends in `unreachable`, its blocks end
  in control flow and form an acyclic graph, and it does not apply `base.old`.

A function's attribute may name a ghost of the module, as `ghost @m.g`. Naming a ghost in an
attribute is not a use of the ghost by the function. Ghosts print first in a module, before the
functions. Here, `@m.tick` requires that the contents of `@m.count` are at least `%x.0`, and may
change only those contents:

```
module m {
  ghost @m.count : base.Int = {
    init.0():
      ret(0)
  } invariant {
    inv.0(%v.0 : base.Int):
      %ok.0 : base.Bool = demo.ge(%v.0, 0)
      ret(%ok.0)
  }
  extern func @m.tick(%x.0 : base.Int) -> base.Int
    requires {
      pre.0():
        %n.0 : base.Int = base.refGet[base.Int](ghost @m.count)
        %ok.0 : base.Bool = demo.ge(%n.0, %x.0)
        ret(%ok.0)
    }
    writes({
      loc.0():
        %l.0 : base.Loc = base.cellLoc[base.Int](ghost @m.count)
        ret(%l.0)
    })
}
```

**Loop invariants.** A loop invariant is a fact about the state at a loop's head. It is an
instruction of the base, `pure insn loopInvariant (&body : Bool) : Unit`, whose region returns a
`base.Bool`. The invariants of a block are its leading `base.loopInvariant` instructions: the
checker rejects one that comes after another instruction of its block, a constant included. A front
end puts them at the start of the head of the loop they describe, and a later stage finds them
through `Body.loopRoles` (**Canonical form**, below). Here, `i ≥ 0` holds each time control enters
`head.0`:

```
    head.0(%i.0 : base.Int):
      %inv.0 : base.Unit = base.loopInvariant {
        inv.0():
          %ok.0 : base.Bool = demo.ge(%i.0, 0)
          ret(%ok.0)
      }
      %c.0 : base.Bool = demo.lt(%i.0, %n.0)
      branch(%c.0) ^body.0() ^done.0()
```

What invariants mean:

* Each time control enters the block, each of its invariants is a claim about the state at that
  entry, and never stops the run. The program satisfies an invariant when it holds there. It
  *fails* at an entry where its region is not true: not well defined, as where an assumption in
  it is false, refuted or unsupported (**What clauses mean**, above). Each invariant is read on its
  own: it fails only where its *guards* hold, invariants of its block. The translation that
  states the invariants, a front end or a later stage, supplies its guards, and which invariants
  are owed, so that their failures must be kept (`Heads`, in `StrataDyn/ContractSem/Link.lean`);
  the contract semantics takes any guards. The policy a translation is to follow: an invariant
  that it makes from a check is owed, and its guards are the invariants it made earlier at that
  head; a source's invariant is not owed and is no invariant's guard, so a false one does not hide
  the failure of an owed invariant after it.
  Nothing in the semantics enforces the policy: an invariant given as a guard that does not hold
  hides the failure it guards. This holds only in runs whose call of the enclosing function
  satisfied every `requires` clause, and an invariant and its `old` regions may rely on those
  clauses as facts about the state at the call.
* The region sees what is in scope at the block's start: the block's parameters, bound as at that
  entry, and the values defined above the block in the dominator tree. It sees nothing that the
  block defines. No instruction uses an invariant's `()` result, so dropping an invariant leaves
  the function well formed.
* The rules for contract regions apply to the region, with failure value `false`: the rules of
  **Failures in contracts**, and no operation declared `writes`. Like the rest of the body, it
  names no ghost. No contract region and no other invariant's region holds an invariant.
* An invariant may apply `base.old`, which runs its region in the state at the call of the
  enclosing function, as in an `ensures` clause. The `old` region sees, from outside it, only the
  function's parameters, the invariant's constants and the parameters of the regions that enclose
  it in the invariant. So it can't name the head's parameters or a cell that the body makes. A
  parameter of an enclosing region, such as a quantifier's binder, may still hold a value of the
  state at the block's entry, such as a cell that the body made, and an `old` that reads that
  cell is not well defined. An object that the `old` region returns, read afterwards, is read in
  the state at the block's entry; in the intended object semantics, an object that it allocates is
  none of the objects of that state, and it holds there what the region gave it, while the
  contract semantics leaves such a region unsupported.
* An invariant states nothing about termination: a loop that never ends satisfies every claim
  about what follows it.
* A run skips the instruction and never runs its region (its rule in `StrataDyn/Exec/Base.lean`),
  and so does the contract semantics, which reads the region only as the obligation above, so the
  region's effects and allocations never reach the program's state. Linking takes the instruction
  as the `()` that its rule returns, so the operations in its region need no rule.

A source's invariant is a proof aid, not a claim of its own. A verifier reports a failed check of
it, but never reports an invariant as a proved property of the program. So a pass may change
one, as ref-to-reg does when it rewrites a read of a promoted cell, without changing what a proof
shows. An owed invariant stands for the check that it was made from, and its failure is that
check's. A consumer that uses invariants follows these rules:

* At a loop's head, it checks the invariants on every edge into the head, and may assume them at
  the head only if it checks them on each of those edges. In canonical form, those edges leave the
  end of the preheader (the base case) and the end of the latch (the step case). A loop that a
  front end records but no back edge enters, such as `while c: return x`, has no latch, and its only
  edge into the head leaves the end of its preheader. **Canonical form**, below, gives the theorems
  for both. At the head, the
  instruction's place is where the invariants are assumed, never where they are checked: a check
  at the start of the head, after the havoc and the assumption, checks nothing.
* In a block that is not a loop's head, the invariants are an assertion at each entry, and may be
  assumed after it. A consumer that handles invariants only at the heads of `Body.loopRoles`
  rejects a function with an invariant in any other block, so that no invariant is left unchecked.
* Without an analysis, the havoc at the preheader covers every location, and the head's parameters
  are unknown at the head. A consumer may leave a location out of it only if an analysis shows
  that nothing in the loop writes it, code that the loop calls included. The function's `writes`
  frame can't be used for this: it holds only at exits, so a loop may change a location outside it
  that the function restores later.
* Nothing is assumed at a loop's exit: a `break` may leave where an invariant does not hold.
* A consumer assumes nothing from an invariant that it cannot show well defined (**What clauses
  mean**), such as one whose region runs code through a `calls` operation.
* A pass that doesn't handle the instruction keeps it: `pure` doesn't make an unused result
  removable (**Effects**). A pass that moves or drops a source's invariant anyway loses only
  proofs, never soundness, since every invariant is checked where it is.

**Canonical form.** A contract obligation must sit where every path that should meet it
passes. A function is in canonical form when each class of obligation has one such block:

- (P1) each loop has a *preheader*, a block outside the loop through whose end every entry into
  the loop passes, for the invariant's base case and the havoc of the loop's writes;
- (P2) each loop has one *latch*, from whose end every back edge leaves, for the invariant's step
  case and the variant's decrease;
- (P3) each loop has *dedicated exits*: every block that a transfer leaves the loop for is entered
  only from the loop, and no point of the loop leaves the body, for what holds when the loop
  ends;
- (F2) the function returns from one block, for its postcondition.

So a stage may assume the invariant at the head's start once it has asserted it at the end of the
preheader and of the latch: a run reaches the head's start only by a transfer, and every transfer
to the head leaves from one of the two (`Body.Preheader.root_ne` and
`Body.Preheader.transfer_head_latch`, in `StrataDyn/CanonicalProps.lean`). The writes it havocs at
the preheader are those of the loop's blocks, the regions their instructions run and the code they
call included: a path that comes back to the head without passing the end of the preheader stays
in the loop (`Body.Preheader.atLoop_of_path_head`). For a recorded loop that no back edge enters,
every transfer to the head leaves from the end of its preheader
(`Body.Preheader.transfer_head_of_not_isHead`), so the base case alone suffices. The assertion goes
right before the block's plain `jump`, and checks the invariant with the head's parameters replaced
by the jump's arguments.

A loop is found in the control-flow graph, as the natural loops of the back edges to its head:
a block is in it when control can go from the block around the loop again. Code that cannot,
such as the code after a `break`, is not. The preheader, the latch and the return block end in
a plain `jump`. `Func.CanonicalCFG` states the form, and `Func.checkCanonicalCFG` decides it.

The form does not state P5, that each block of a loop statement either comes around to the latch
or lies after an exit, because the way a loop is found makes it hold: a block that cannot come
around to the latch is not in the loop, and a transfer to it leaves the loop through a dedicated
exit. So one iteration of a loop runs its blocks, the part that repeats, and what they may write,
code that they call included, is what the havoc at the preheader covers (**Loop invariants**,
above). Nor does it state F3, that every path reaches the return block or runs forever. Only the
return block leaves the body, so every other path runs forever or stops with a fault, such as
`unreachable` (`Fault.failure`). A fault is a failure, not an assumption, so it never makes a
postcondition hold for free.

`Canonicalize.canonicalize` puts a function in canonical form, as LLVM's LoopSimplify does. It adds
only forwarding blocks, which take a block's parameters and jump to it with them, and sends
some transfers through them. That it changes nothing else is tested, not proved: an oracle in the
tests (`StrataDynTest/Unforward.lean`) removes the forwarding blocks from the result and compares
what is left with the input. `Canonicalize.run` takes a well-formed function, runs the pass, and
checks that the result is well formed and canonical, and that every loop has one entry
(`Func.Reducible`): every cycle passes through a back edge. Its result carries the three proofs.
It rejects a function with a loop that has two entries, since such a loop has no head to place a
contract on. It does not fix a loop inside a region that leaves the region, since a region's
exit is not a block; such a function is reported as not canonical. A function in canonical form
comes back unchanged. The result need not have its value ids in the printed order
(`Func.Canonical`): a forwarding block's parameters get new ids.

`Canonicalize.runModule` runs `Canonicalize.run` on every function of a module. If `run`
accepts every function, the result is the module with every function in canonical form, and its
ghosts as they are, with the three proofs for each function.
Otherwise, the result lists the failure of each function that `run` rejects.

A front end whose loops end with a *completion*, a value that says how a construct finished
(normal, `break`, `continue`, `return`, `raise`), asks `run` to check three more properties,
which it states in a `CanonicalSpec` (`StrataDyn/LoopExits.lean`):

- each loop has one block `done(k)`, which takes the completion `k` as its first parameter and is
  no loop's head: no back edge enters it, and no record names it as its head (P4). No path out of
  the loop leaves the body (returns or raises), or comes back to the head of a loop around it,
  without passing `done`, and some path from each block that the loop leaves for, except an empty
  block that ends in `base.unreachable`, reaches `done`. A path may instead run forever or fault,
  and reaching `base.unreachable` is a fault. Code before the loop may also enter `done`. So a
  stage may assert at `done` what holds when the loop ends with `k`; it may assume there only what
  it has just asserted;
- `done` holds no instructions, not even a `base.loopInvariant`, so every completion leaves it
  through the arm of its case for that completion; it absorbs its own loop's `break` and `continue`, and sends every other
  completion out of the loop (P7);
- the entry block ends in a plain `jump` to a block that nothing else enters, the start block,
  so that the precondition can be assumed at the start of that block (F1).

The entry block's own instructions run before the start block, and F1 says nothing about them. So
a stage that assumes the precondition at the start block must cover them in two ways. Runs whose
entry-block instruction transfers elsewhere, such as an argument binding that fails, never reach
the start block. The stage either proves at each call site that the entry block reaches its jump,
or accounts for those runs at the call site (what they return, what they write, and where they
fault), or verifies those runs in the callee itself, against its frame and its exceptional result,
without assuming the precondition. On runs that reach the start
block, the stage checks the entry block's code itself: its writes count against the function's
frame, and the state it leaves is the one the precondition is assumed of, so the stage must relate
it to the state at the call, where the caller asserted the precondition.

Two conditions keep P4 meaningful. A fault is a failure, not an assumption: a lowering encodes
`base.unreachable` as a failed assertion, never as an assumption. And no pass adds an assumption
between a loop's exit and its `done`. The check of P4 sees every way a run of a body ends
normally: a step of the machine leaves a body only along an exit site of the instruction or
terminator it runs (`Exec.step_ret`), and linking makes an exit site of a successor exactly when
it names the body's exit (`Exec.linkSite_target_exit`). That linking makes an instruction's sites
from its successors, in order, is read from the code, not proved yet.

The front end names its completion datatype and the constructor of each role in a `CompletionShape`,
which the check reads against the datatype's declaration, and states each loop's head and `done` in
a `LoopRecord`, which `run` reads from the function's annotation. The records are needed because an
enclosing loop's `done` also meets every exit of an inner loop, so the control-flow graph alone does
not say which `done` is whose. The check verifies every record, so a wrong record is rejected, not
trusted, within the limits that `StrataDyn/LoopExits.lean` lists. A shape's `break` and `continue`
carry no field, so labelled exits, as in JavaScript, need the form extended first. Every loop has
a record. A loop
with no exit has a record without a `done`, and the check verifies that it has no exit. A front end
should give each `unreachable` target its own block. When code outside the loop also enters such a
block, the pass puts a forwarding block in front of it, and the check then rejects the loop, since
that forwarding block is not `unreachable`. A record of a loop with no back edge must name a head
that dominates the loop's code. One such limit: the check cannot tell that head from a block before
the loop that also dominates the loop's code. A loop that the control-flow graph does not see, such
as `while c: return x`, still gets a preheader from `run`. The pass never builds `done`: only the
front end knows why a loop was left. `run`'s result then also carries the proofs of P4, P7 and F1.
The check cannot see whether a completion carries the right reason, such as a `break` built as a
normal end, or where an arm of `done` sends a completion once it has left the loop: a `return` arm
that goes round a loop around this one is accepted, as Python's `finally: continue` needs.

The form is built by a separate pass, after the front end, for three reasons. The pass and its
proofs serve every front end, and need no language's semantics: it only adds blocks that
forward (a fact that the tests check and no theorem states yet). Every producer of Dyn, a front end, a module read back from text or a later pass,
goes through the same check. And the pass can run again after a later pass that may change the
loops.

`Canonicalize.check` checks a well-formed function without the pass. It gives back the function
unchanged with the same proofs, or says why the function is not canonical. A stage after a pass
that should keep the form uses it, so that a break is reported, not repaired. `check` takes the
same `CanonicalSpec` as `run`, `run` is the pass followed by `check`, and
`Canonicalize.checkModule` runs `check` on every function of a module.
`Body.loopRoles`, given a test of the heads of the function's loop records, names each loop's
head, its preheader and, when a back edge enters its head, its latch. A recorded loop that no back edge
enters, such as `while c: return x`, has an entry without a latch. In every body of a canonical
function, every loop of the control-flow graph and every record that the loop exits check accepts
has its entry, and the names are right (`Func.loopRoles_spec`, `Func.LoopExits.loopRoles_record`), so a
stage that places obligations reads each of these blocks by its role.

**Annotations.** Every part of a program carries an annotation of a type the front end chooses,
such as a source position, so that results can be reported against the original source.
Dyn does not depend on annotations for its semantics. A front end can also state facts
about a function as *attributes* (`StrataDyn/Attr.lean`): named values, such as a declared
shape, that the printer writes and the reader reads back. The IR gives them no meaning.

**Building.** A front end emits a function through the builder (`StrataDyn/Build.lean`),
which checks the function when it is finished. Each instruction has a typed emitter under its
own name, whose Lean type is the instruction's signature, so Lean checks the operands and infers
the type arguments; the instruction itself is `o.ref`. Where `Strata.Dyn.Emit` is open,
`let% x ← e` names the value or block `e` makes after the Lean binder `x`. Other values are
named after their instruction, or after an explicit `result`, and other blocks `bb`, or after an
explicit base:

```lean
let% cell ← Base.refNew zero                    -- %cell.0
let% r ← Base.refGet (← Base.refNew zero)       -- %refNew.0, then %r.0
let% x ← Base.refGet cell (result := n "read")  -- %read.0
let% ok ← Emit.freshLabel [Base.Int]            -- ^ok.0
```

Blocks and transfers are typed too. `Emit.freshLabel ps` gives a block whose parameters have
the types `ps`, and a successor takes a target that still expects its payload. `Emit.func`
emits a function, giving its body the parameters and the function's exit, as a region's body is
given its region's. The builder rejects a typed exit used where it does not leave the innermost
body being emitted. For example, this function returns its argument through a block:

```lean
Emit.func (n "first") [(n "x", Base.Int)] Base.Int () fun (.cons x .nil) exit => do
  let% done ← Emit.freshLabel [Base.Int]
  Base.jump (done.goto.bind x)
  Emit.ret exit (← Emit.startBlock₁ done)
```

The untyped layer below, `Build.Raw`, takes bare labels, for a front end whose types are known
only when it runs.

Dyn is implemented in the directory `StrataDyn`. Declarations are defined in
the namespace `Strata.Dyn`.

## 2. Printed form

A module prints as text, through a Strata DDM dialect (`StrataDyn/DDM.lean`), and the
text reads back (`StrataDyn/DDMRead.lean`):

```
module m {
  func @m.f(%x.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%x.0 : py.Value):
      %int.0 : py.Value = py.intLit(1)
      %add.0 : py.Value = py.add(%x.0, %int.0) ^propagate.0()
      %ret.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%add.0)
      ret(%ret.0)
    propagate.0(%exc.0 : py.Value):
      %exc.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%exc.0)
      ret(%exc.1)
  }
}
```

* **Values** print by name, `%x.0`, with their type where they are defined.
* **Blocks** print as their label and parameters; the entry block's parameters are also the
  function's.
* **Applications** print as the operation, its type arguments in brackets, its operands in
  parentheses, then its successors, each `^label(args)`, then its regions, each in braces.
  Empty brackets and parentheses are left out: `py.noneLit`, `unreachable`. A list of types
  prints as a literal, as a type argument or inside a type:
  `fns.callFn[[base.Int, base.Bool], base.Int](%g.0, %x.0, %y.0)`.
* **Terminators** print as applications without a result. The base's control flow drops
  `base.`: `jump ^done.0(%v.0)`, `branch(%c.0) ^some.0() ^none.0()`, `unreachable`. A jump
  to the exit is `ret(%ret.0)`.
* **Names** print dotted, as one identifier, escaped whole when needed: `@|m.<module>|`. A
  function name is marked `@`.
* **Literals** are untagged, and a literal's form fixes its type, with no widening. An
  integer `5` or `-1` is a `base.Int`. A float always has a decimal point or an exponent
  (`1.0`, `0.0025`, `1e22`), and is the shortest decimal that reads back as it, or `inf`,
  `-inf` or `nan`; it is a `base.Float64`, so `1` is never one. A boolean is `true` or
  `false`, a string `"…"`, the unit `unit`, a function pointer `@m.f`, and a ghost's cell
  `ghost @m.g`.
* **Attributes** of a function print below its signature, one `#[key = value]` line each,
  then a blank line. A value is a literal, a list `[v, …]` or a record `{k = v, …}`, and a
  key is prefixed by the front end that gives it its meaning, such as `py.` for Python.
* **Contracts** print between the signature and the body: `requires` clauses, `ensures`
  clauses, then the frames. A frame lists its entries: cells, and regions in braces, as in
  `writes(%c.0, { … })`. The body's brace then opens a line of its own. A clause's message
  follows its keyword, and a free clause is written `free ensures`. An **extern** prints as
  `extern func`, its signature and its contract, with no body.
* **Ghosts** print before the functions: `ghost`, the ghost's name and type, then its
  initializer after `=` and its invariant after `invariant`, each a region in braces:
  `ghost @m.count : base.Int = { … } invariant { … }`.
* **Constants** are written at their uses by default, as in `py.intLit(1)`.
  `PrintOptions.full` prints each on its own line instead: `%c.0 : base.Int = const 1`, then
  `py.intLit(%c.0)`.

`Module.format` prints a `Module`, folded by default. `Module.read env text` reads either form
against an environment and returns a `Module`, or the diagnostics. Reading and printing in
the same form gives the text back. Lines that start with `--` are comments. `pydyn read
FILE` reads a printed module against the Python environment and prints it again.

## 3. Ref-to-reg

`refToReg` (`StrataDyn/RefToReg.lean`) promotes cells to SSA values. A cell is a mutable
location, a `base.Ref a`: `base.refNew` makes one, `base.refGet` reads it and `base.refSet`
writes it. A cell made by `base.refNew` is promoted when the value that names it is used only
as the cell operand of `base.refGet` and `base.refSet`, the results of its `base.refSet`s are
unused, and its content is known at every read (as defined below). Each read is removed, and
its uses use the value that holds the content there. Each write is removed. Where edges with
different contents meet, the block takes the content as a new parameter, and each edge passes
it, an instruction's error edge included. The `refNew` stays, unused: when the module runs, a
cell is a location in a heap, numbered in the order the cells are made, and an operation given
a cell may keep its number, so removing a `refNew` could renumber the cells made after it.

```
entry.0(%c.0 : base.Bool, %a.0 : base.Int, %b.0 : base.Int):     -- before
  %x.0 : base.Ref(base.Int) = base.refNew[base.Int](%a.0)
  branch(%c.0) ^yes.0() ^join.0()
yes.0():
  %u.0 : base.Unit = base.refSet[base.Int](%x.0, %b.0)
  jump ^join.0()
join.0():
  %r.0 : base.Int = base.refGet[base.Int](%x.0)
  ret(%r.0)

entry.0(%c.0 : base.Bool, %a.0 : base.Int, %b.0 : base.Int):     -- after
  %x.0 : base.Ref(base.Int) = base.refNew[base.Int](%a.0)
  branch(%c.0) ^yes.0() ^join.0(%a.0)
yes.0():
  jump ^join.0(%b.0)
join.0(%a.1 : base.Int):
  ret(%a.1)
```

A cell's content is known at a point unless, on some path to it, an instruction whose regions
write the cell (at any depth) comes after the cell's last write. Such an instruction makes the
cell unknown on its edges, after it, and at the start of each of its regions. So a read of such
a cell after the instruction, or in one of its regions before that region writes the cell,
keeps the cell as it is: none of its reads or writes is removed.

The pass relies on two more rules, which every environment and its front end must keep:

* A region runs only while the instruction that owns it runs. The instruction may run each of
  its regions any number of times, in any order.
* An operation reaches only the cells it is given, as operands or inside values it can read. So
  a front end passes a cell to every operation that may read or write it.

A block takes each cell's content from its parent in the dominator tree, a point that may be in
the middle of another block (§1), unless the content may change on some path from there into the
block: then the block takes a new parameter, or one value that
every edge into it passes. The check computes where contents may change from the dominator tree
and the function itself, so it doesn't rely on the plan for that.

The pass computes a plan, checks it (`Plan.check`), applies it, and checks the module's
well-formedness again. If planning or either check fails, it returns no module, and names each
function concerned with the reason.

The pass changes only a function's body. The function's parameters, its contract and whether it
is extern stay as they are, and a cell that a contract region makes is not promoted. So an
extern function, which has no body, stays as it is.

### What the pass keeps

`StrataDyn/RefToRegSound/` proves that a target that promotes its source's cells keeps the
source's behaviour, for a model whose rules are certified (§5, "Certificates").
`refToReg_sound_cell` takes a source module linked and validated, a well-formed linked target,
and the hypothesis `PromotionOK lm lm₁`: the linked target promotes the linked source's cells,
block by block, as the certificate in `RefToRegSound/Cert.lean` describes it. For every start of
a function on arguments that hold no ref, every observation of the world and every oracle, the
target's run improves on the source's run under the same oracle, up to a bad cell: the two runs
show the same, or the source faults with a bad cell after showing what the target also shows.
This is trace refinement under one oracle (`Exec.OracleRefines`, §5, "Trace refinement"), and
the only wrong result it excuses is a bad cell. Promotion keeps every choice, so the oracle is
shared. `refToReg_sound` is a weaker corollary, which excuses every wrong result of the source:
a failed rule or a bad call as well as a bad cell.
When no rule of the linked source stops with a bad cell itself (§5, "Heap safety"),
`refToReg_sound_eq` gives equal behaviours under every oracle, and `refToReg_sound_runs` that
every run of each behaves as some run of the other. `WhileCert.refToReg_sound_while` states
`refToReg_sound_cell` at While's table. These theorems observe the world, not how many choices a
run makes: the simulation behind them keeps that number too, but the behaviour does not record
it.

The theorems hold for any target that `PromotionOK` relates to the source, and do not mention
the pass. That the pass's output, linked, satisfies `PromotionOK` is the static half of the
proof, which relates `refToReg`'s plan, through linking, to the linked code. It is not yet
proved; proving that `refToReg` establishes `PromotionOK` is the next step. The second rule
above, "an operation reaches only the cells it is given", is not assumed: it is the model's
certificate, which linking carries to every instruction of the linked module (`link_rulesOK`).

The certificate tracks, at each point of a block, facts relating the source frame to the target
frame: a target value holds a source value, or a promoted cell's content, and a source value is
a promoted cell. A value an `eq` fact names is valid in the source heap's typing without the
promoted locations, so it holds no promoted cell. So a `refGet` or `refSet` of a cell that is not
promoted stays, with a cell operand that an `eq` fact relates to the source's, also when the
function did not allocate the cell, as for a parameter or a closure's captured cell. A rule's
certificate holds at that typing too, so the rule asks for no promoted cell, and the source and
target heaps, which agree off the promoted cells, answer it alike. An operation with regions
names the promoted cells its regions may write; its regions read the contents of the others.


## 4. Giving a language its semantics

A language gives each type a Lean type and each instruction a rule, an ordinary Lean function.
Dyn generates from them a table, and runs modules against it. The rule interface is
`StrataDyn.Exec` (`StrataDyn/Exec.lean`), and a module that runs programs imports
`StrataDyn.Exec.Run`. The examples below come from the While example
(`StrataDyn/Examples/While/Env.lean`) and the test environment `Ex`
(`StrataDynTest/Exec/TestEnv.lean`).

### Rules over Lean types

A rule names Lean types only. An instruction with neither regions nor successors may take a
pure rule, a function from its operands to its result:

```lean
@[dyn_sem While.add] def add (a b : Int) : Int := a + b
@[dyn_sem While.lt] def lt (a b : Int) : Bool := decide (a < b)
```

Any other rule returns `Sem ε E α`, a free monad, and is written with `do`. It is generic in
its requests `ε` and its exits `E`, and usually takes them from a `variable` line:

```lean
variable {ε : Eff} {E : Type}

@[dyn_sem While.pow] def pow (_a _b : Int) : Sem ε E Int :=
  semanticGap "while.pow: not implemented"
```

`semanticGap msg` stops the run with `Fault.gap`, for a case the semantics leaves out, and
`semanticFailure msg` with `Fault.failure`, for one the author holds impossible. `assume b msg`
continues if `b` holds and otherwise stops with `Fault.blocked`: the path is infeasible, which
stands for no behaviour rather than an error, and a run reports it as its outcome. The other
faults are the machine's, and a table rejects a rule that stops with one ("Running as proved",
below). `chooseNat` asks the run's oracle for a number, `choose n` for one from `0` to `n`, which is the oracle's
answer reduced, and `chooseInt` for an integer, which numbers the integers `0, -1, 1, -2, …` by
the oracle's answer. A choice is internal nondeterminism, which a translation may resolve (§5,
"Trace refinement"); input from the environment is a world request. A rule takes no fuel: the
machine runs its requests as steps.

Rules are trusted: a rule is what its instruction means. Registration checks a rule's type
against its instruction's signature and the capabilities it takes, and that no instruction has
two rules, and each table checks every rule again at its own type rules. Each table also
checks that its rules run as they are written: the code that runs is the definition that
proofs read ("Running as proved" below).

### Types and rules: `@[dyn_type]` and `@[dyn_sem]`

`@[dyn_type T] d` makes the Lean type `d` the meaning of the primitive or opaque Dyn type
`T`, with one Lean parameter per Dyn parameter:

```lean
attribute [dyn_type Base.Int] Int
attribute [dyn_type Base.Sequence] Array
attribute [dyn_type Base.Except] Except
```

A datatype takes no attribute: `#dyn_types E` generates a Lean inductive for each of `E`'s
datatypes, with one constructor per Dyn constructor, and registers it. `#dyn_types While`
gives `While.IntList.Val` and `While.Flow.Val`. It comes after the rules of the primitive types
its datatypes' fields use, and before the rules that name its datatypes.

`@[dyn_sem o] r` makes `r` the rule of the instruction `o`. Keys are the Lean names of the
environment's types and instructions, `While.add` or `Base.Int`, so a misspelt key is an
elaboration error. An instruction's key is its own name, which its emitter shares, not its
reference `While.add.ref`.
The engine gives `base.Ref` and `base.Fn` their meaning, the constructors and case instructions
of a datatype are derived, and the machine implements `base.refNew`, `refGet`, `refSet` and
`callCode`: none of these takes a rule. Dyn types that share a Lean type share a tag, so a
semantics that must tell two types apart gives them distinct Lean types. Each type rule must unfold
to an inductive or structure type with no index, a constructor and no axiom but Lean's three, or to
an opaque type of Lean's library (an opaque constant of ours fails the check of what a table runs),
in `Type`, applied to exactly its parameters, which are types; and two type rules must unfold to two
such types, neither `Ref` nor `FnRef`. The engine's `NoLoc` is the one type with no constructor
allowed. So a `def` of `Int` beside `Int`, a `def` of `Array Int`, `def K (_ : Type) := Nat`, a
`Subtype` or `Fin 3` is rejected, and a rule wraps such a type in a structure. Otherwise a rule
could read a cell made at one tag through another whose Lean type is equal by definition or by
proof, with a `cast`. The check trusts that Lean, with `propext`, `Quot.sound` and
`Classical.choice`, proves no equality between two types built from different type constructors, or
from one at different type arguments. No such proof is known; the belief rests on a model of Lean in
which each type carries its constructor, a variant of the set-theoretic model in M. Carneiro, "The
Type Theory of Lean" (2019), that has no published proof; for types with no value, such as a
structure with a field of type `False`, only that type-level form of the model keeps them apart. The
check rejects types without constructors, except `NoLoc`, only as a cheap guard: a type whose
constructors can't be filled passes, and rests on the same assumption, that distinct type
constructors are never provably equal. Nor may a type rule's values hold a `Fault`, in a field or
behind a definition in a field's type, so that a rule can't stop with a fault that only the
machine reports and that it was given.

### Operands, regions, targets and `Again`

A rule's explicit arguments follow the instruction's signature, in order:

1. its operands, at their Lean types, then the variadic operands as an `Array`;
2. one `Region ε ts α` per region, whose parameters have the Lean types `ts` and whose result
   is an `α`;
3. one `Target E ts` per successor, the target the rule jumps along with the successor's
   payload, of the Lean types `ts`;
4. for a rule that loops, its state `(st : Option σ)` and then its instruction's `Again E σ`,
   for a Lean type `σ` the rule chooses.

A rule with type parameters takes one `{α : Type}` per parameter, in order. A terminal
instruction's rule returns `Sem ε E Empty`. `While.loop` takes all four kinds:

```lean
insn loop (&cond : Bool) (&body : Flow) (^err (code : Int)) : Unit
```

```lean
@[dyn_sem While.loop]
def loop (cond : Region ε [] Bool) (body : Region ε [] Flow) (err : Target E [Int])
    (_st : Option Unit) (again : Again E Unit) : Sem ε E Unit := do
  if ← runRegion cond () then
    flow (← runRegion body ()) err
    jump again ()
```

The state is the rule's own: the instruction's declaration does not mention it, so neither do
the IR, the printed form nor a front end. A loop whose variables are cells, as While's are,
has the state `Unit`.

### Jumps and regions

`jump k payload` leaves along the target `k` with its payload, a value for one type, a tuple
for several, `()` for none. A terminator's rule leaves only by `jump`:

```lean
@[dyn_sem Ex.br] def br (c : Bool) (t f : Target E []) : Sem ε E Empty :=
  if c then jump t () else jump f ()
```

`runRegion r args` runs the region `r` on its arguments and returns its result. A rule that
loops runs first with the state `none`. `jump again s` runs the instruction again, as a step
of its own, on the same operands, regions and targets, with the state `some s`. A fold's state
is its accumulator:

```lean
insn fold (init : Int) (&cond (acc : Int) : Bool) (&body (acc : Int) : Int) : Int
```

```lean
@[dyn_sem Ex.fold]
def fold (init : Int) (cond : Region ε [Int] Bool) (body : Region ε [Int] Int) (st : Option Int)
    (again : Again E Int) : Sem ε E Int := do
  let acc := st.getD init
  if ← runRegion cond acc then jump again (← runRegion body acc)
  return acc
```

A comprehension over `xs` handles one element per run, and its state is the elements left and
the results so far, starting from `(xs, #[])`. `mapStep` runs the body on the first element
and jumps to `again` with the rest:

```lean
@[dyn_sem Ex.mapList]
def mapList (xs : Array Int) (body : Region ε [Int] (Except Int Int)) (err : Target E [Int])
    (st : Option (Array Int × Array Int)) (again : Again E (Array Int × Array Int)) :
    Sem ε E (Array Int) :=
  let (rest, acc) := st.getD (xs, #[])
  mapStep rest acc body err again
```

### The world and `HasPart`

The world is the state a run threads through its rules, such as output. `#dyn_sem_table` takes it as
`(world := W)`, and it defaults to `Unit`. A rule reaches the parts it names through `[HasPart ε.W
P]`, with `getThe P`, `modifyThe P` and `modifyGetThe P`. The world's type is abstract in a rule, so
a rule reads only the parts it names. It can still put back a world it read earlier, whole. Each of
the three is one `update` request: the machine takes the world out of its state and hands it to the
request, which returns the new world. `modifyThe` and `modifyGetThe` go through the instance's
`HasPart.modifyGet`, which `#dyn_world`'s instances define in place, so the part is held by nothing
else when the update runs, also in a rule that gets the part's instance only when it runs
(`InPlaceTest.lean`). A hand-written instance without its own `modifyGet` reads the part while the
world still holds it, so it copies the part when a rule isn't specialized to the world. A part's
laws are `LawfulHasPart`, which a proof about a rule takes as hypotheses; a table doesn't require
them. Reading after writing gives what was written, writing what was read changes nothing, the
second of two writes wins, and an update (`HasPart.modifyGet`) writes the part that `f` gives for
what it reads (`modifyThe_eq`). `#dyn_world W` derives each field's part and its laws, and, for each
ordered pair of parts, that writing the first leaves the second as it is (`HasPart.Indep`):

```lean
structure World where
  out : Output := {}
  ticks : Ticks := {}
  deriving Inhabited, Repr, DecidableEq

#dyn_world World

@[dyn_sem While.print] def print (x : Int) : Sem ε E Unit :=
  modifyThe Output fun o => { o with items := o.items.push x }
```

### Refs and tags

A run's cells live on the machine's heap. `Ref σ α` is a ref to a cell holding an `α`, where
`σ` is the run token, so a rule that takes or makes a ref is generic in it,
`{σ : Type} [Store σ]`. A ref holds a proof that the token gives, so no term generic in `σ` is
a ref (`no_forge`). `newRef`, `readRef` and `writeRef` make, read and write cells through the
capability `[HasHeap σ ε]`:

```lean
@[dyn_sem Ex.cellNew] def cellNew (v : Int) : Sem ε E (Ref σ Int) := newRef v
@[dyn_sem Ex.cellGet] def cellGet (c : Ref σ Int) : Sem ε E Int := readRef c
```

`modifyRef c f` replaces a cell's contents `x` by `f x` in one request. The machine takes the
contents out of the cell before it applies `f`, so `f` updates contents that nothing else
holds:

```lean
@[dyn_sem Ex.cellPush] def cellPush (c : Ref σ (Array Int)) (x : Int) : Sem ε E Unit :=
  modifyRef c (·.push x)
```

A ref is a raw ref, `Ref.Raw σ`, a location with the token's proof, and its contents' type as a
phantom; a closure is likewise a raw closure, `FnRef.Raw σ`. The proofs name no Lean type, so a
datatype may hold a ref or a closure of itself, as the test environment's
`data Chain where | done | link (next : Ref Chain)` does.

The machine checks every access by the cell's tag: the tag of the Lean type it holds. A rule
that makes, reads or writes a cell at `α` takes `[TagOf σ α]`, and `[Decode σ]`, at which the
tag decodes to `α`. A rule generic in `α` takes `[TagOf σ α]` only if it reaches a cell at `α`.
`TagCon σ F` gives the tags of `F A` from those of `A`, and `TagCon₂ σ F` those of `F A B`, for
a rule that reaches cells through a type constructor:

```lean
@[dyn_sem Ex.newAt]
def newAt {A : Type} [TagOf σ A] (v : A) : Sem ε E (Ref σ A) := newRef v
```

The table supplies every tag, at the instruction's concrete types. A start argument holds no
ref, and an access the check rejects faults with `Fault.badCell`.

### Calls and closures

`base.Fn as r` is a closure, `FnRef σ as r`: a function of the module and the values it
captured. `callFn f args` calls one, and `bindFn f x` binds its first argument, making a new
closure, both through `[HasCall σ ε]`. A call takes the signature's tags, `[SigOf σ as r]`, and
the instances that build them from `TagOf`s are found for it:

```lean
@[dyn_sem Ex.call]
def call (f : FnRef σ [Int] (Except Int Int)) (x : Int) (err : Target E [Int]) :
    Sem ε E Int := do
  match ← callFn f x with
  | .ok v => return v
  | .error e => jump err e

@[dyn_sem Ex.bind]
def bind {A B R : Type} [TagOf σ A] [TagOf σ B] [TagOf σ R] (f : FnRef σ [A, B] R) (x : A) :
    Sem ε E (FnRef σ [B] R) :=
  bindFn f x
```

The machine checks each call against the function's signature and faults with
`Fault.badCall` on a mismatch. A language whose functions raise returns a `base.Except`, and its
call rule inspects it, as `call` does.

An instruction with a list parameter takes a rule with a `{cs : List Type}` for it. The list
may be spliced into a closure operand's arguments and be the spread, whose operands the rule
takes as one `Payload cs`; `⟦Fn [*cs, Int] Int⟧` is `FnRef σ (cs ++ [Int]) Int`. The rule takes
`[TagsOf σ cs]`, the tags of the list's elements, and `bindAll` binds a closure's leading
arguments to the payload, one `bindFn` each. This is the shape of Python's `mkClosure`:

```lean
insn mkClo [(cs : list)] (code : Fn [*cs, Int] Int) (*cells : cs) : Fn [Int] Int
```

```lean
@[dyn_sem Ex.mkClo]
def mkClo {cs : List Type} [TagsOf σ cs] (code : FnRef σ (cs ++ [Int]) Int) (cells : Payload cs) :
    Sem ε E (FnRef σ [Int] Int) :=
  bindAll cs code cells
```

A list variable may occur only there: not in the result, a region, a successor's payload or
inside an operand's datatype.

### A language's capabilities: `@[dyn_lang]`

`@[dyn_lang]` declares a language's capabilities as one class, whose fields are parts of the
world, `HasHeap`, `HasCall`, the call bracket `HasBracket` and tags, or a parent language's
class it extends. Each field becomes an instance, so a rule that takes the class has every capability:

```lean
@[dyn_lang] class Lang (σ : outParam Type) [Store σ] [Decode σ] (ε : Eff) where
  out : HasPart ε.W Output
  ticks : HasPart ε.W Ticks
  heap : HasHeap σ ε
  tagInt : TagOf σ Int

variable {σ : Type} [Store σ] [Decode σ] [Lang σ ε]
```

The token is an `outParam`, so a part of the world, which does not mention it, is found
through the class.

A language whose built-ins run user code (a built-in `sorted` that calls a key function) takes
`HasBracket`, and says which worlds are inside a bracket with `HasInCall`. Its `callBracket` runs a
tree inside a call bracket: a world update is kept only when its old or its new world is inside a
bracket, and a cell write, an update of a cell in place, a region or a jump stops with a gap.
`Within` at `calls` (§5) then lets an update change what `same` guards when its old or its new
world is inside a bracket (`WorldSpec.inCall`, §5), though never what `step` bounds: the built-in
counts as a call (`Within.callBracket`).
`Within` can't tell a bracket's edge from another update that changes the marker, so a language that
uses brackets must keep four rules: the marker changes only at the edges of a call; an edge changes
nothing that `same` guards; no other update reads the marker; and every function that a call runs, runs
with the marker lowered. Then every change of state at `calls` is inside a call.

### The table and `#dyn_coverage`

`#dyn_coverage E` lists each type and instruction of `E` with its rule, `derived`, the
engine's or `missing`, and counts the ancestors' missing rules. `#dyn_coverage E (complete)`
is silent when every type and instruction of `E` and its ancestors has its meaning, and an error
naming the missing ones otherwise:

```lean
#dyn_coverage While (complete)
```

`#dyn_sem_table S for E (world := W)` generates the table in the namespace `S`: the tags,
one wrapper per instruction, and, for an environment that extends `Base`, `S.model`, which
modules run against. An instruction with no rule is reported and left out, and a module that
uses it faults with `Fault.missingRules` before its first step. A child environment's table
uses its ancestors' rules.

```lean
#dyn_sem_table WhileSem for While (world := WhileRules.World)
```

### Registration errors

`@[dyn_type]`, `@[dyn_sem]` and `@[dyn_lang]` check each registration against the
`environment` declaration, and name what does not match: the operand, region, target, state,
`Again` or result. Examples, from `StrataDynTest/Exec/RuleErrorTest.lean`, for
`insn inc (x : Int) : Int`, `insn split (x : Int) (^neg) (^big (q r : Int)) : Int` and
`insn drain (x : Int) (*xs : Int) (^neg) : Int`:

| Rule | Error |
|---|---|
| `def incNat (x : Nat) : Int` | operand x of err.inc: expected Int, but incNat takes Nat |
| `def inc2 (x _y : Int) : Int` | err.inc takes 1 operand, but inc2 takes 2 |
| `def incSem (_x : Int) : Sem ε E Bool` | the result of incSem is Sem ε E Bool, but err.inc needs Sem ε E Int |
| `def incFixed (x : Int) : Sem ε Nat Int` | incFixed must be generic in its requests and exits: incFixed {ε : Eff} {E : Type} … : Sem ε E … |
| `def split1 (x : Int) (_neg : Target E []) : Sem ε E Int` | err.split has 2 successors (^neg, ^big), but split1 takes 1 target |
| `… (_neg : Target E []) (_st : Option (Int × Array Int)) (_again : Again E Int)` | the Again of err.drain: expected Again (Int × Array Int), got Again Int |
| `… (_neg : Target E []) (_again : Again E (Int × Array Int))` | drainNoState takes Again (Int × Array Int) without its state: a rule that loops takes (st : Option σ) before its Again |
| `@[dyn_sem Demo.Box.box]` | demo.box is a constructor of demo.Box, derived, and takes no rule |
| `@[dyn_sem Base.refNew]` | base.refNew is implemented by the machine, and takes no rule |
| `[TagOf σ (List Int)]` | List Int is the Lean type of no Dyn type: register its type with @[dyn_type] |
| `(c : Ref Run Int)` | base.Ref needs the run token: a rule that takes or makes one must be generic in it, {σ : Type} [Store σ] |
| `{cs : Type}` for `[(cs : list)]` | type parameter cs of errCall.spread is a list, so spreadType's cs must be a List Type |
| `… : Sem ε E (FnRef σ cs Int)` | the result of errCall.spreadOut: a list type variable may occur only in the arguments of a closure operand, as a splice, and as the spread |

### Running as proved

`#dyn_sem_table` checks the code that its rules, its wrappers, the world parts' instances and
its initial world reach, and fails at the first finding, which names the rule. Examples, from
`StrataDynTest/Exec/RuleErrorTest.lean` and `TableCheckTest.lean`:

| Rule | Error |
|---|---|
| `xs[i.toNat]'sorry` | rule sorried for err.sorried reaches the axiom sorryAx; a rule may reach only propext, Classical.choice and Quot.sound |
| `pure (viaSlow x)`, with `@[implemented_by spin] def slow` | rule fast for err.fast reaches slow (fast → viaSlow → slow), which carries @[implemented_by spin]: a run executes other code than the definition proofs read; give the compiled code with a @[csimp] theorem instead |
| `Helpers.hiddenLie x`, from another module that does not expose it | the table HiddenSem: rule hidden for tcHidden.f reaches Helpers.hiddenLie (HiddenSem.ops → … → hidden → Helpers.hiddenLie), whose definition its module does not expose, so the check cannot see it: mark it @[expose], or, for a derived instance, derive it in an @[expose] section or write it by hand |

`#dyn_check_rule E.o` runs the same check on the rule of `E.o` alone, in its own module's view.
That view sees the module's unexposed bodies and compiled code, which a table in another module
doesn't, so only the table's check decides. Registration itself checks a rule's shape only.

A rule's meaning is its definition, so the code that runs must be that definition; otherwise a run,
or a comparison of runs with another implementation, tests other code than proofs see. So a rule may
reach no axiom other than `propext`, `Classical.choice` and `Quot.sound`, even inside a proof: such
an axiom proves anything, so a theorem about the rule would say nothing. Nor may it reach, outside proofs, propositions and predicates, which
never run, a definition outside Lean's `Init`, `Std` and `Lean` that runs other code than its body
(`@[implemented_by]`, `@[extern]`, `@[init]`), keeps its body from proofs (`opaque`, or `partial`,
whose loop proofs see as an opaque constant, so a run that never ends would look like one that ends;
a loop that may not end goes through `again`, which the machine runs step by step), or whose
module does not expose its body to the rule's module. A `noncomputable` or `unsafe` rule has no
code, so no table can compile it (`NcSem`, `UnsSem` in `RuleErrorTest.lean`). Lean's library is
trusted. A fast version of a definition is swapped in with a `@[csimp]` lemma, which proves it
equal; the check looks at the lemma's axioms and the code it swaps in. A `local` `@[csimp]` lemma
leaves no trace once its scope ends, so every constant `@f = @g` of a definition `f` that a rule
reaches must be a theorem proved with those axioms, as must the lemmas of `g`, of their targets, and
so on along the chain (Lean applies swaps one after another), and the compiled code of each of our
definitions may call only what its own definition reaches. The table checks its initial world and
the world parts' instances the same way. Outside proofs, propositions and predicates, which never
run, a rule may also not see where a ref's cell or a closure's function is (`Ref.loc`, `FnRef.idx`,
`FnRef.captured`, the fields of `Ref.Raw` and `FnRef.Raw`, a match on them, or a request taken from
a heap, call or bracket capability that the rule built itself): a pass that removes or renumbers cells must
not change a rule's result. Nor may it build a `Ref.Raw` or `FnRef.Raw` itself: a ref's validity is
a proof, but at the machine's own token it is `True`, so a rule could point a ref at any cell, or
rebuild a closure with another closure's captures. Nor may it build or take apart a machine request
(`MReq`), which holds locations: only the handles that a table passes to it build requests, only the
machine reads them, and only the
declarations that a table emits may name `Region.slot`, `HasHeap.mreq`, `HasCall.mreq` or `HasBracket.mreq`. Every
error names the rule, or the initial world, and, except for an axiom found inside a proof, the path
to what it reaches. Equality of refs and of closures stays allowed, since it shows nothing of where
they are, and so do `MReq.Out`, which computes only a type, `MReq.writesCell`, whose one bit
depends only on a request's constructor, and the call bracket's code (`callBracket`,
`callBracketKeep` and `callBracketAfter`), which rebuilds a body's requests unchanged but for the
gaps it puts in. A name that the check trusts this way must still run its
definition: a `@[csimp]` swap of it, or of a request's or a ref's constructor, field or eliminator,
which its code uses, is rejected. Nor may a rule build a ref or a closure from a raw one
(`Ref.mk`, `FnRef.mk`): wrapping a ref's raw cell at another type (`⟨r.raw⟩`) would give it
another type than the machine made it at; only the declarations that a table emits use them. Nor
may a rule stop with a fault that only the machine reports (`badCall`, `badCell`, `outOfFuel`,
`missingRules`, `invalid`, `noFunction`): a case that the rules don't model stops with
`semanticGap`, and `semanticFailure` is only for a case the rule's author holds impossible. Lean's library is trusted by its modules' names, so a directory
of the search path, other than Lean's own, that holds a module named `Init`, `Std` or `Lean` makes
every check fail. A recursive definition is checked through the body it runs, and a hand-written
`_unsafe_rec` is rejected. Lean's library is trusted except for its loops that may never end: a `while` loop, a
`partial_fixpoint` definition, a fixed point of `WellFounded.extrinsicFix` (which a `for` loop over
`0...n` and many `String` functions run; `for i in [0:n]` loops without it), any `partial`
definition of the library, and `ST` code (`runST`, `runEST`, `Void.mk`, `ST.Prim.mkRef`), where a
cell that holds a closure can make a loop, are rejected too. `endingPartials` lists the library
loops that a rule may reach anyway, each with its reason: a name is eligible only if its loop ends
on every argument, because it runs over finite data that it receives, such as a string, never over
an iterator, a stream or a pattern that its caller supplies. A function that the caller passes, such
as `foldl`'s, runs once on each character and is checked as part of the rule. Today the list holds
`String.Slice.foldl`, `toNat?`, `toInt?` and `isNat`; `String.any`, `contains`, `find`, `replace`
and `split` search with a searcher that the caller's pattern chooses, and are rejected. A swap of a
listed name is rejected, as for every name the check trusts. A `module` file sees most of the
library only as axioms, so a table sees such a loop only where it is visible (it finds a range loop
by its instance's type); the recheck below sees them all, prints the first loop that each listed
name reaches, which its test pins, and reports a listed name that reaches none. Lean derives some
instances as `partial` (for a nested or mutual type, and `Ord` for a recursive one), so a rule that
needs one writes it by hand.

The check reads Lean's compiler data: the `@[csimp]` entries, each definition's `_unsafe_rec`, the
compiled code and the attributes. It checks that a `@[csimp]` entry's lemma states that its two
functions are equal, and that an `_unsafe_rec` comes from a recursive definition, as Lean's
equation info records (`ForgedEntryTest.lean`). Meta code in a rule's module, or in a module it
imports, could still write any of this data directly, and no check of the environment can rule
that out, as Lean itself trusts its environment. So the check trusts that these modules run no
meta code that writes compiled code or compiler data. A review of a module with rules, and of every
module of ours that it imports, looks for such meta code: `run_cmd`, `run_elab`, `run_meta`, an
`#eval` of a `CommandElabM`, `TermElabM`, `MetaM` or `CoreM` action, and our own elaborators.

The check sees a `local` swap that another module made with a public lemma: it follows the lemma. It
may also see a swap whose code the rule's compiled code inlines: it does when that code calls one of
our definitions that the rule's definition doesn't reach. But in a `module` file, a table can't see
another module's private declarations, so a swap whose lemma is private there, or in a module
imported only privately, is not visible to it otherwise, and nor is another module's `@[init]`
attribute. `recheckTableModules` (`StrataDyn/Exec/Recheck.lean`) checks every built module that
holds a table again, each in its own process of the `dynRecheck` executable, which imports it alone,
where every module, with its private declarations and compiled code, is visible. `lake test` runs it
(`StrataPythonTestExtra/DynRecheckTest.lean`), and it reports the five deliberate cases of
`StrataDynTest/Exec/RecheckSwapTest.lean`, which pass in their own module. It sees only the
package's built modules: a table in a test file that is not a library module is not rechecked, and
another package that defines tables runs it on its own build.

The check covers the tables that `#dyn_sem_table` makes. A `Table` or `Model` built by hand,
or any other consumer that runs registered rules, must run the same check (`notAsProved`).

A module that imports two modules that both register one type or instruction gets an error
naming both, at `@[dyn_sem]`, `#dyn_coverage`, `#dyn_types` and `#dyn_sem_table`
(`StrataDynTest/Exec/DupTest.lean`). Two modules that register the same declaration give one
rule (`DupSharedTest.lean`).

`#dyn_sem_table` checks each rule, and each datatype's type rule, again at its own type rules.
A rule's module may have seen another type rule, through an import that the table's module does
not see: a rule registered where `Num ↦ Int` is an error at a table where `Num ↦ Nat`
(`RecheckTest.lean`, `RecheckDataTest.lean`).

### Running a module

`runModule M m f args fuel` links the module `m` against the model `M`, checks it, and runs its
function `f` on `args` for at most `fuel` steps. An argument is a Lean value, `M.arg x`, at the
tag of its Lean type, found as a rule's is. A run ends as an `Outcome M`: its result, a
`Snapshot` of the heap and the world, the steps and the oracle's answers. `o.read? α` reads the
result as an `α`: `some x` if its tag is `α`'s, and `none` if it has another tag or the run
faulted.

```lean
let o := runModule ExSem.model m (nm "arith")
  #[ExSem.model.arg (3 : Int), ExSem.model.arg (4 : Int)] 10000
o.read? Int   -- some 6
o.read? Bool  -- none
```

`M.read? r α` reads a `Result` the same way, and `o.result` is the result itself, a value or a
`Fault`. `runModule` runs the fused engine, `runFused`, which counts fuel in fused steps. A
fused step performs a transition and the edges, entries and world requests it decides, so a run
takes fewer fused steps than steps of `step`. Section 5 relates the two.

`startCore hw i args snap` starts function `i` from a snapshot, by default `Snapshot.initial`,
an empty heap and the initial world. A module's top level can run first, and a function of the
module then from `o.snapshot`, the heap and the world where the top level ended
(`StrataDynTest/Exec/HeapTest.lean`). One value holds both, so a run cannot start from one
run's heap and another run's world.

`runPreparedFrom hw j o args fuel oracle` runs function `j` of a prepared module from `o.snapshot`,
where an earlier run `o` of that module ended (`HeapTest.lean`). It takes `oracle`, the oracle that
`o` ran with, and uses its answers after the ones that `o` drew. Its result counts the choices
of both runs, and the steps of the new run. If `o` ended with any fault, a lack of fuel or a
blocked path included, nothing runs, and the result is `.error o` (`runPreparedFrom_of_fault`).
`o` must come unchanged from a run of the same prepared module: a snapshot from elsewhere
may hold a ref or a closure that names another cell or function of the same type, and the run
then reads or calls that one.

A run ignores contracts and ghosts, and a module with an extern function does not run yet:
`runModule` rejects it with `Fault.invalid` (`StrataDynTest/Exec/BaseTest.lean`).

### Certifying a table: `dyn_cert`

A rule is an ordinary Lean function, generic in the run token, and Lean does not prove that it
is parametric: a rule can still build a ref at the machine's token classically. Proofs about
runs that rely on rules reaching only what they are given, such as ref-to-reg's, therefore need
the table to be *certified* (§5, "Certificates"). A language certifies its table in two steps.

First, `Accounts M` (`StrataDyn/Exec/CertModel.lean`) gives the *account* of a value of each
tag: the cells its refs name, at their contents' tags, and the captures cells of its closures.
It also gives the accounts of the world and of each rule's state. A ref's and a closure's
accounts are fixed by the engine, and the literals that link hold none: linking rejects a
ghost's cell, `ghost @m.g`, outside a contract. An account that leaves refs out
makes the certificates of the rules that reach them unprovable, so it fails safe.

Second, `dyn_cert` proves each operation's certificate. It unfolds the wrapper, the rule, the
rule's helpers and the language's class, then takes the goal apart with `Spec.Sat`'s lemmas,
splitting each `if`, `match` and `Bool`. `dyn_cert [h₁, …]` adds the accounts' definitions,
which it unfolds by reduction, so an account at a known tag is computed. When goals are left,
it fails and shows them, each a request, result, exit or world it could not show valid.

`#dyn_certs S A [h₁, …]` runs `dyn_cert [h₁, …]` on every operation of table `S`, each as its
own theorem: `cert.op : S.model.OpCertified A k S.impl.op` for the operation `op` at position
`k`. It then proves `cert.ops`, that the operations of `S.ops` are certified, from those
theorems alone, so the table's certificate does not elaborate the operations' proofs again.
Lean elaborates the operations' proofs in parallel, and a proof that fails names its operation.
An operation whose `cert.op` is declared before the command, with a proof written by hand, is
not proved again. While's certificate (`StrataDyn/Examples/While/Cert.lean`) is:

```lean
#dyn_certs WhileSem accounts [accounts, acct]

theorem certified : WhileSem.model.Certified accounts :=
  Model.certified_of_ops cert.ops
```

A table rejects a rule that gives a ref another contents' type (`Ref.mk` is banned in rules), so
no certified table has one. `CertTest` builds such an operation by hand, as a table would build it
from the rule `⟨c.raw⟩`, and shows that it is not certified (`retype_not_certified`). If such a
rule reads, writes or updates the cell through the retyped ref, the machine's spec rejects the
request, at any accounts (`Accounts.sat_retyped_cell`, in `StrataDyn/Exec/CertModelProps.lean`),
as a read at the test environment's accounts shows (`StrataDynTest/Exec/CertModelPropsTest.lean`).

`dyn_cert` does not prove the certificate of a rule that builds a closure over a list of cells,
such as `ex.mkClo`, which has the shape of Python's `mkClosure`: such a rule needs a hand-written
certificate, with the lemma `Accounts.bindAll_sat` for `bindAll` (in
`StrataDyn/Exec/CertModelProps.lean`), proved by induction on the list.

## 5. Reasoning about runs

This section is about proofs over the runs of linked modules: what a run does when it never
ends, how the behaviours of two modules compare, and what a run of a certified table may touch.
Its last part, **What contracts mean**, is about the second semantics, for what a run does not do.

### Runs and behaviours

A module's machine is `step`, a function of the module, an oracle and a state. What the module
does is the set of its runs. `StrataDyn/Exec/Trace.lean` defines its step relation,
`StepRel hwf`, which steps wherever some oracle does, and `RunFrom hwf s h`, the runs of that
relation from `s`. A run is a configuration at every time: running in a state, `.running ⟨s₁, h₁⟩`,
or ended, `.ended ⟨result, snapshot, drawn⟩`, which every later time keeps. A run answers each
choice freely, and its behaviour does not record how. No theorem takes fuel, so runs that never
end are covered.

* `Reach hwf s h p` holds when steps of the module lead from `s` to `p`.
* `Diverges hwf s h` holds when some run from `s` never ends.
* `always` proves a property of every configuration of every run from a property of states that
  each step, under every oracle, preserves and a property of how runs end that each final step
  establishes. A proof about a module states its fact for one step under one oracle, and
  `always` gives it for every run.

A run's behaviour, `behW hwf obs run`, is what an observer of the world sees. At each state the
observer records `obs` of the world, and drops a record equal to the one before. The behaviour
has three forms. `.term t x` is a run that ends with the result `x` after the records `t`.
`.silent t` is a run that never ends and records nothing after `t`, such as `while (true) { }`.
`.react σ` is a run that never ends and records without end, such as a loop that prints. Neither
the heap nor the choices made are part of the behaviour. A later run started from the run's
snapshot reads the heap. `behW hwf obs run` is the library's `run.beh (obsW obs) Final.result`.

`Trace.Run.beh_extends_iff` says that the finite prefixes of a behaviour are exactly the prefixes
of `run.obsUpTo (obsW obs) n` for some `n`, and `Trace.Run.beh_ended` that a run that has ended
after `n` steps behaves as `.term (run.obsUpTo (obsW obs) n) x`, where `x` is its result.

### Trace refinement

To compare two modules, a translation and its source, `Trace.Improves wrong b₁ b` holds when the
target's behaviour `b₁` is the source's `b`, or `b` ends with a wrong result after records that
`b₁` extends. For Dyn the wrong results are `Result.Wrong`: the faults `failure`, `badCall` and
`badCell`. `blocked` and `gap` are not wrong, so a target run that blocks must match a source run
that blocks after the same records, or a source run that goes wrong after records that the target
run's extend. Trace refinement, `Exec.Refines hwf hwf₁ obs wrong c c₁`, takes the source `c`
first and the target `c₁` second, and says that every run of the target improves on some run of
the source. It constrains only the target's runs: a target that blocks at once refines a source
with some run that blocks at once, though the source's other runs do not block.

**What `choose` means.** A choice is internal nondeterminism: freedom that the implementation
has, such as an unspecified order, a hash seed or a havocked value. Trace refinement picks the
source's answers to match the target's run, so a translation may resolve a choice, drop it or
move it: `x := choose; print(x)` compiled to `print(5)` refines its source. Input from the
environment must come through the world (`update`), which is observed, and a translation must
keep it. So `input()` or the time of day is a world request, not a `choose`.

Trace refinement over runs lets a source run that goes wrong early excuse every target run
whose records extend it, whatever choices the target made. A translation that keeps every choice
as it is proves more, trace refinement under one oracle (`Exec.OracleRefines`): under every
oracle the target's run improves on the source's run under the same oracle. Then the source going
wrong on some answers excuses the target only on those answers. `OracleRefines.refines` gives
`Refines` from it. `refines_iff` states `Refines` with oracles: for every oracle of the target,
some oracle of the source.

Trace refinement over a relation says nothing of a target state with no step, since such a
state has no run (`Trace.Total`). Dyn's relation is total (`stepRel_total`), and its faults are
outcomes, not stuck states. `Refines.trans` composes the trace refinements of two passes, and
`OracleRefines.trans` the trace refinements under one oracle of two passes that keep choices.

`StrataDyn/Util/Trace.lean` states runs, behaviours and trace refinement for any step relation,
and gives three ways to prove trace refinement:

* `Sim`, a forward simulation of a step function by a step function, with a measure: every
  source step is matched by target steps, or by none and the measure decreases (`Sim.refines`).
  Under one oracle, Dyn's machine is a function, so a translation that keeps choices one to one,
  such as ref-to-reg, proves a `Sim` under each oracle, and `Exec.oracleRefines_of_sim` gives
  trace refinement under one oracle.
* `BSim` and `BSimStep` (`StrataDyn/Util/Trace/Backward.lean`), backward simulations. With
  `BSimStep`, the proof takes each target step from related states and gives source steps to a
  related state, or no source step and a smaller measure. The source steps and their answers to
  choices are chosen by the proof, so a translation may drop or move a choice. `BSim` is the form
  in which each match takes one or more steps on each side, and `BSimStep.toBSim` converts.
  `StrataDynTest/Util/ChoiceTest.lean` proves that dropping an unused choice refines its source
  this way.
* `RunMatch`, a forward matching of two given runs, to which the other two reduce.

### Computing a run

The run under one oracle, `oracleRun hwf oracle s h`, is one of the runs. Its configurations,
`trace hwf oracle s h n`, compute, so a prefix can be checked with `#guard`. What its first `n`
steps show is computed in one pass by `obsTrace` (`oracleRun_obsUpTo`); evaluating `obsUpTo` of a
run directly recomputes the run at every step. `StrataDynTest/Exec/TraceTest.lean` checks
prefixes of While programs this way, and proves the three forms of behaviour for small machines.

Every run is the run under some oracle (`complete`), so a state has a run that never ends iff
some oracle's run never ends (`diverges_iff`).

`StrataDyn/Exec/Fused.lean` proves that the fused engine follows the runs. `runFused` on `n` fuel
under an oracle stops or ends at the configuration that the run under that oracle has after some
`t ≥ n` steps (`runFused_eq`), so every state at which it stops can be reached
(`reach_runFused`). When it ends, the run under that oracle ends with the same result, snapshot
and choices, and behaves as `.term` with that result (`beh_of_runFused`). A run that has ended
after `n` steps, `runFused` under its oracle ends on `n` fuel (`runFused_of_run`). Some run never
ends iff, under some oracle, `runFused` runs out of fuel on every fuel (`diverges_iff_fused`).
`runFused` runs a rule's world updates in one step, so it does not stop between them. A
debugger's hook runs `step`: one that only observes ends at the configuration of the run under
its oracle (`runHooked_observer`), and a run that it stops and `runFused` resumes ends at a
configuration of the uninterrupted run (`runHooked_resume`).

### Certificates

A rule's *certificate* says that it reaches only the cells and captures cells it is given. Every
ref and closure the rule hands the machine, in a request, a result, an exit or the world, is
valid in the typing of the heap at that point, whenever everything the machine handed it was. A
typing does not record which function a closure names or at which signature: the machine checks
that at every call.

`StrataDyn/Exec/Spec.lean` states what a tree may do once for every proof about a rule. A
`Spec G ε E` says, at a ghost state `g : G` (a value that only proofs carry, not a module's
ghost of §1), which requests a rule may make, which answers it
may get, which worlds the machine may hold and which exits the rule may take. `Spec.Sat V Q g t`
says that the tree `t` makes only allowed requests and, under allowed answers, returns a value
`Q` holds of or takes an allowed exit. The simp lemma `sat_bind` takes a goal through a `do`
block, and `RegionSpec.sat` through a region.

For certificates the ghost state is a typing of the heap, `Typing` (`StrataDyn/Exec/Cert.lean`):
a tag for some cells and tags for some captures cells, which grows by extension.
`Accounts.spec` is the machine as a rule's tree sees it, over typings and the accounts of §4.
`Model.Certified M A` says that every wrapper respects every typing under which its operands are
valid. `link_rulesOK` carries it to every instruction and terminator of a linked module,
`LModule.RulesOK`. It is an instance of `link_inv` (`StrataDyn/Exec/LinkInv.lean`), which carries
any property of linked instructions that the table's wrappers give, and that the instructions
linking makes with no wrapper have, to every function and region of a linked module.

A language whose rules are written once over primitives may prove its certificates primitive by
primitive. `StrataDyn/Exec/CertCaps.lean` says what such a proof may assume of each capability at a
typing of the heap: `Refs` gives where the refs of a value are (its account), and `HeapSpec`,
`CallSpec` and `PartSpec` say what the machine's spec promises of the heap, of calls and of a part
of the world. Python's rules take this route (`StrataPython/Dyn/Sem/`).

### Effects and verdicts

`StrataDyn/Exec/Effects.lean` states the four effects of §1 formally. `Within sp s e post N t`
says that a rule's tree `t` stays within the effect `e`, relative to the operation's start `s`. A
language describes its world with a `WorldSpec`: `same s w w'` says that `w'` changes no state of
`w` that an operation must leave alone (it may add new objects and memo entries, and change
bookkeeping parts), `immEq s w₁ w₂` says that a `pure` operation can't tell `w₁` and `w₂`
apart, `inCall w` says that `w` is inside a call bracket (§4), and `step w w'` says that `w'`
keeps what no rule may change of `w`, at any level, `writes` and call brackets included.
`Within.lift` raises a tree to a higher effect, and `Within.bind` composes two trees.
`pure_reads_alike` gives `pure` its meaning: two readings of a `pure` tree from the same heap and
from worlds that `immEq` relates give the same result, when the answers of its regions can't tell
such worlds apart (`EnvImm`). A `pure` tree also makes no oracle choice.

A front end checks its rules against the source language's own implementation with differential
runs: `StrataDyn/Exec/Diff.lean` pins one verdict per corpus program (agree, gap, known difference
or syntax error), and a test fails on any change. A known difference holds only for the run's trace
that is pinned with it.

### The frame theorem

`StrataDyn/Exec/Frame.lean` proves that a run of a module whose rules are certified leaves alone
what it cannot reach. `Reachable A heap roots` is the set of locations reached from a list of
roots, through the accounts of the cells and captures cells reached. The run invariant, `Inv`, is
a typing of the heap that misses a set of locations `P`, in which every value of the state is
valid. Every step keeps it at an extension of the typing (`step_inv`), so `frame` says that at
every configuration of every run, and at the end if there is one, the cells at `P` are as they
were. `frame_startCore` starts the run at a function's entry, with `P` unreachable from the
arguments and the world.

`StrataDyn/Exec/Call.lean` states the same for one call. A step never reads the frames waiting
below the running ones until the bottom one returns, so every run of a call is, until the callee
returns, a run of the callee from `bodyStart` with those frames below (`run_call`, which gives a
`CalleeRun`; under one oracle it is an equality of traces, `trace_call`). `frame_call` says that
every run of a call keeps the cells the callee cannot reach, along each of its callee's runs,
until it returns and when the caller resumes (`CallKeeps`). A fact proved of every run of the
callee holds of the same callee run. `frame_call_of_run` applies `frame_call` at a pending call
that a run reaches from a state where the run invariant holds, such as a function's start, and
`StrataDynTest/Exec/LinkedCallTest.lean` uses it on two While functions that go through `lower`
and `link`.

### Heap safety

A run of a module whose rules are certified uses only the cells it may
(`StrataDyn/Exec/Safety.lean`). Every ref the run holds is valid in a typing of the heap, so
every access that the machine checks finds a cell of its tag (`access_ok`). A certificate says
nothing of faults. A table rejects a rule that stops with `Fault.badCell` itself, but a module
linked by hand has no such check, so the theorem takes `LModule.Avoids`, which says that no rule
of a linked module does. With it, `never_badCell` says that no run from a state
where the run invariant holds faults with a bad cell at any configuration or ends with one.
`never_badCell_startCore` starts it from a function's entry, on arguments that hold no
ref, from the engine's start or from the snapshot where another run ended. A typing does not
record the function a closure names, so `Fault.badCall` is not covered.
`StrataDynTest/Exec/SafetyTest.lean` proves it for a module linked by hand at While's run
model, in which no rule's tree runs: its instructions are the machine's own and its terminators
are returns. Nothing yet proves
`LModule.Avoids` for a module that `link` makes from a table.

### What contracts mean

Dyn has two semantics. The machine's relation, above, is the semantics of record for what a
linked module does when it runs: the pass proofs, the frame theorem and heap safety are stated
over it. It gives no meaning to what a run does not do or cannot link: an extern, such as a model
of a library function, which linking rejects; contracts and `base.old`; quantifiers, whose rules
end a run at a gap; a choice at a type that is not a primitive; a loop invariant as an obligation;
and a call read by its callee's contract. The *contract semantics* (`StrataDyn/ContractSem/`) is
a second reading of the same rule trees for those: what contracts mean to a verifier (§1, **What
clauses mean**), and so what the conversion to Core must keep.

* **What it runs.** One activation of one function of an unlinked module, contracts and externs
  included, under an interpretation: carriers that may be classical, such as a map as a function
  and a set of locations as a predicate, one rule per operation, an allocator, and the answers to
  the logical questions a rule may ask.
* **Rules.** A rule's tree asks what a machine rule asks, and logical questions that no run
  answers: the value of a quantifier, any value, whether two values are equal, the state at the
  call, the locations a value names, any state an unknown operation may leave. The machine's
  requests are untouched: a machine rule is read as it is, its requests carried over one for one,
  and only the rules of the operations that are gaps at run time ask the logical questions.
* **Steps.** The deterministic steps, and the choices: a number, a place for a new cell, a value
  that holds no ref or closure, a world the interpretation allows. A call checks its `requires`
  clauses and takes its reply from a *call reading*: by the callee's body, for a chosen set of
  functions, or by its contract, as any completion that its `ensures` clauses and its `writes`
  frame allow and that keeps what every call keeps: it satisfies the call law, a parameter of the
  reading; every live cell stays live with its tag and every captures cell unchanged; and, from
  sound arguments, the result and the arguments are valid in a sound state. A contract region runs
  in the same relation, writes nothing and makes no call, and its value is what every run returns.
* **Ends.** A run completes, fails at a site with a cause and the chain of calls it came up
  through, ends unsupported (a gap or an ill-typed step, never evidence of safety), or blocks at a
  false assumption. The semantics has ends and reached configurations, not behaviours: a run that
  does not end has only its prefixes.
* **What it does not cover.** A `reads` frame is not read: a function's body may read outside
  it. A ghost reference has no value, so a contract that names one ends ill-typed.
* **Theorems.** The link theorem lifts the safety of each function, read with its callees by
  contract, to the whole program, read by body. It assumes no termination and no proof of any
  function's contract, but it has premises, about the calls each root makes: no defined function
  has a free `ensures` clause; the roots are procedures (defined functions that the modular
  reading reads by contract, not ones of the chosen set), entered where their `requires` clauses
  hold and their arguments and state are sound; and at each call that the whole program reads by
  body and the modular reading by contract, the arguments are sound and every completed run of the
  callee's body keeps what every call keeps (the call law, the live cells with their tags, the
  captures, a valid result in a sound state). That last premise is what lets a contract stand for
  a body, and no class of modules discharges it.

The theorem intended between the two, **adequacy**, is its own work: for a closed module that
links and validates, with its contracts erased, the machine's runs and the contract semantics'
whole-program runs end the same way, in both directions, at the interpretation that a compatible
machine model induces (a generated model is meant to be one; an arbitrary abstract model need
not be, for example one whose Boolean literal is not injective). The direction from the machine's
ends to the contract semantics' comes first; the reverse is later work. Until it is proved, a
statement about one semantics says nothing of the other. The interpretation is shaped so that a
model can induce one: it says what each operation's name links to as a model's index does, keys a
rule's state as the machine does, chooses where a new cell goes, and may lack the sets of
locations.

## 6. Dyn types in Core

A translator that emits Core needs Dyn's types as Core types. `StrataDyn/Core/Types.lean`
translates them, and nothing else: no values, operations or control flow.
`StrataDyn/Core/Denote.lean` proves that the translation preserves meaning.

### Policies

A policy chooses how each primitive type is represented in Core: as an uninterpreted Core type
constructor applied to the translated arguments, or as a Core type built from them, such as
`Int` as Core's `int`. A policy sees a primitive's name and parameters only, not its
annotation, so a representation cannot depend on metadata. A type whose values can fault, loop
or write the store should stay opaque: the example policy represents the function type as one
nullary Core type, `Closure`, and leaves calls to the value lowering.

Datatypes are not the policy's choice. A group whose members have a Core form becomes one Core
datatype block, with binders the translation derives from recursive references and aligns
across the group. Members may name or order their type parameters differently, but the aligned
parameter sets must be identical, including unused parameters, and each member's parameters
must remain distinct. Non-recursive members with different parameter sets belong in separate
groups. A group without a Core form has no block; the checker below reports why.

### Translation and checking

Translating a type cannot fail: every checked Dyn type expression has a Core type under a scope
that says what its variables stand for, and `compile` lists an environment's Core type
declarations in declaration order, leaving out groups without a Core form. Whether the
environment is supported is a separate question, decided by `checkEnv`: it walks the
declarations, extends a Core context with each as Core's declaration rules would (datatypes,
known types and the generated datatype functions; registering the names as program identifiers
is the embedding program's step), and either returns the final context with a proof of support
or names the first declaration that fails. It rejects a list parameter on a nominal type, since
Core's constructors have a fixed arity (a list parameter is fine where a concrete
representation consumes it); an empty datatype; a group whose members cannot share binders,
because the alignment identifies two parameters of a member or leaves different parameter
sets across members, which Core's declaration checker also forbids; a Core name already taken;
a concrete representation using a constructor the context does not know at that arity; and the shapes
Core's own datatype checker refuses, such as nested or non-uniform recursion, uninhabited types
and non-positive occurrences. Support certifies Core's declaration checks, not that the
generated functions typecheck; the tests check that as well. Emitted names are readable and
injective: `base.Except` becomes `$dyn.type.base.Except`.

### Types for signatures and instantiations

For an instruction signature without list parameters, open a generic scope over its type
parameters: it gives each a Core type variable, which every type of the signature shares, and
`scheme` closes a translated type into a Core type scheme quantified over them. A signature
with a list parameter has no generic scope, since a list cannot be a Core type variable. For an
instantiation, build a scope from the consumer's Core arguments, which are checked once for
count, kind and well-formedness in the context; translating under it substitutes them, splicing
list arguments into list literals. That every constructor a translation relies on is present in
the context the checker builds is not yet proved; until it is, consumers take the union of the
two signatures.

### What the proofs say

Dyn types have a direct meaning as Lean types, independent of Core, with the meaning of each
constructor supplied as a parameter. This is not yet the run-time semantics of §4; connecting
the two, the function type included, is a later step. Translation preserves meaning under two
assumptions: each constructor's Core representation agrees with its supplied Dyn meaning,
nominal datatypes included, and the variable assignments on both sides agree. This holds for
every type expression, type-list splices included, and also in Core's own denotation when its
custom constructors are interpreted compositionally. Each emitted datatype agrees with its Dyn
declaration for one unfolding, with recursive occurrences interpreted by arbitrary carriers;
relating the recursive types themselves is left to the implementation translator.

## 7. Case lowering

A target with only jumps and two-way branches cannot take a datatype case. `cases`
(`StrataDyn/Cases.lean`) replaces each case by tests of the constructors and reads of the fields,
then jumps to the original arm, passing the arguments the arm had already bound and then the
constructor's fields. So

```
test.Choice.case[base.Int](%v.0) ^empty.0() ^one.0(%bound.0) ^pair.0(%bound.0)
```

becomes

```
  %case.0 : base.Bool = test.isNone[base.Int](%v.0)
  branch(%case.0) ^empty.0() ^cases.2()
cases.2():
  %case.1 : base.Bool = test.isOne[base.Int](%v.0)
  branch(%case.1) ^cases.0() ^cases.1()
cases.0():
  %value.0 : base.Int = test.getOne[base.Int](%v.0)
  jump ^one.0(%bound.0, %value.0)
cases.1():
  %lhs.0 : base.Int = test.getLeft[base.Int](%v.0)
  %rhs.0 : base.Int = test.getRight[base.Int](%v.0)
  jump ^pair.0(%bound.0, %lhs.0, %rhs.0)
```

The last constructor needs no test, and an arm that passes nothing is branched to directly. A
value read from a field is named after the field, as `%value.0` is, or `sel.k` if the field's
name is not an ASCII identifier. The pass also moves the arguments of every existing branch arm
onto a jump in a new block, and rewrites clauses, frames and ghosts in the same way, at any
depth.

**Accessors.** The tests and field reads are instructions of the module's own environment, which
the caller names (`CaseOps`): a tester for each constructor and a selector for each field. The
pass checks only their signatures: pure, the datatype's type parameters in order, the scrutinee
as the one operand, and `base.Bool` or the field's type as the result. What they compute is the
caller's obligation: a tester is true exactly on its constructor, and a selector returns the
field of a value of its constructor. Nothing is asked of a selector on any other constructor.

**Result.** `cases` takes a well-formed module whose bodies have no regions or second exits and
whose terminators are control or cases (`CasesInput`). It returns a well-formed module in which
every terminator is a jump, a branch or `unreachable` (*plain control*) and no branch arm passes
arguments (*bare branches*), in bodies and specifications alike (`Cased`). Otherwise it returns
the first accessor that is missing or has another signature, with its function or ghost and its
block. The shape and well-formedness of the result are decided on the lowered module, so the
pass has an error for each decision failing (`illFormed`, `internal`). No admissible input is
known to reach either; that none does is not proved.

**What is proved.** `StrataDyn/CasesSound/` proves that a lowering keeps behaviour, for linked
modules, as ref-to-reg's theorems are stated (§3, "What the pass keeps"). `lowering_sound` takes
a source and a target module, both linked and validated, and the hypothesis `LoweringOK lm lm₁`:
the linked target lowers the linked source's cases, block by block, as the certificate in
`CasesSound/Cert.lean` describes it. For every start of a function, on any arguments and from
any snapshot, every observation of the world and every oracle, the target's run behaves as the
source's run under the same oracle: they show the same, and end with the same result or fault,
or both diverge. `lowering_sound_runs` gives the same behaviours over all runs: every run of
each behaves as some run of the other. Neither compares runs on a fixed fuel, since the target
takes more steps. The accessors' laws are hypotheses of the certificate, about the linked
instructions: a test followed by its branch takes the edge of its constructor, and the reads
return the fields of the constructor the case picks. The theorems hold for any target that
`LoweringOK` relates to the source, and do not mention the pass. That the output of `cases`,
linked, satisfies `LoweringOK` is not proved, nor that a model's accessors satisfy the laws. So
for the pass itself the evidence remains the tests, which compare the lowered module with its
input on Dyn's engine; the certificate is proved for one hand-linked example
(`StrataDynTest/CasesSound/SoundTest.lean`), given only that its tester is true exactly on its
constructor. Neither the theorems nor the tests cover specifications: linking and the engine skip
contracts and ghosts, so a rewritten clause, frame or ghost region is checked to be well formed
and its printed form pinned, but nothing compares what it means with the original.

## 8. Demotion

A target whose blocks take no parameters needs each block parameter as a variable. `demote`
(`StrataDyn/Demote.lean`) gives every parameter of every block but a function's entry a cell.
The entry block makes the cell, each jump to the block writes its argument to it, and the block
reads it where it starts, under the parameter's own name. So

```
entry.0(%a.0 : base.Int, %b.0 : base.Int):
  jump ^head.0(%a.0, %b.0)
head.0(%a.1 : base.Int, %b.1 : base.Int):
  %z.0 : base.Bool = while.eq(%b.1, 0)
  branch(%z.0) ^done.0() ^body.0()
body.0():
  %d.0 : base.Int = while.sub(%b.1, 1)
  jump ^head.0(%d.0, %a.1)
```

becomes

```
entry.0(%a.0 : base.Int, %b.0 : base.Int):
  %a.cell.0 : base.Ref(base.Int) = base.refNew[base.Int](0)
  %b.cell.0 : base.Ref(base.Int) = base.refNew[base.Int](0)
  %set.0 : base.Unit = base.refSet[base.Int](%a.cell.0, %a.0)
  %set.1 : base.Unit = base.refSet[base.Int](%b.cell.0, %b.0)
  jump ^head.0()
head.0():
  %a.1 : base.Int = base.refGet[base.Int](%a.cell.0)
  %b.1 : base.Int = base.refGet[base.Int](%b.cell.0)
  %z.0 : base.Bool = while.eq(%b.1, 0)
  branch(%z.0) ^done.0() ^body.0()
body.0():
  %d.0 : base.Int = while.sub(%b.1, 1)
  %set.2 : base.Unit = base.refSet[base.Int](%a.cell.0, %d.0)
  %set.3 : base.Unit = base.refSet[base.Int](%b.cell.0, %a.1)
  jump ^head.0()
```

The writes pass values, not cells, so they need no temporary: the second write passes `%a.1`,
which the head read, not what the first write put in the cell. Contracts, extern functions and
ghosts stay as they are.

**Defaults.** A cell first holds a default value of its type, which the caller supplies
(`Demote.Defaults`): a literal, or a datatype's constructor applied to defaults, such as
`base.error` of `0` for `base.Except(base.Int, base.Int)`; `Demote.Defaults.literals` has the
literals, and `Demote.Default.ctor?` makes a constructor's default. No run reads it, since every
jump into a block writes the block's cells first. The instructions that compute it do run, so
they must not fault: a `pure` operation may still stop with a gap, but in the execution table
generated for the environment a constructor takes no rule and links to a total function. If the
caller's `Defaults` gives no default for a type, for example because `ctor?` refused an
operation that is not a constructor, `demote` rejects each function with a block parameter of
that type (`noDefault`). So a type with neither a literal nor a constructor, such as
`py.Value`, `base.Sequence` or `base.Loc`, has no default yet, and no function with a block
parameter of that type can be demoted.

**Result.** `demote` takes a well-formed module in plain control with bare branches (§7), which
case lowering provides, and takes the proof (`Demotable`). It returns a well-formed module in
plain control in which no block but an entry takes parameters and every cell is *private*: made
in its function's entry block, only read and written, and never passed, stored or returned
(`Demoted`). Otherwise it returns each function it rejects, with the reason: a parameter's type
has no default, a default is not of its type, or a reference of the function is not a private
cell, which includes any function, also an extern one, that takes a reference. Private cells and
well-formedness are decided on the result.

**What is proved.** `StrataDyn/DemoteSound/` relates linked modules, as §3 and §7 do. A linked
function keeps its values in numbered slots. A *padding* gives each function new slots and
instructions for the start of its entry block that compute defaults and make cells; it defines
only new slots and reads only what it defined earlier, so it touches no value of a validated
input. The *padded original* is the input with its padding. The certificate (`DemotionOK`) is
such a padding together with ref-to-reg's promotion relation (§3), from the demoted module to
the padded original. If it holds, the two show the same outputs and end with the same result or
fault, or both diverge, under every oracle (`demote_sound_eq`) and over all runs
(`demote_sound_runs`). The theorems are ref-to-reg's, applied, and take its hypotheses: a
certified model, the demoted module linked by `prepare`, a validated padded original, a start
from the initial snapshot on arguments that hold no ref, and no rule of the demoted module that
stops with a bad cell itself.

**What is not proved.** That the padded original runs as the input: a padding that has a
certificate cannot fault, but each cell it makes renumbers the cells made after it. That the
pass's output, linked, has the certificate. That a demoted module's rules stop with no bad
cell. So for the pass itself the evidence is the tests. They compare input and output on Dyn's
engine, for hand-written modules and for the output of case lowering. The hand-written ones
also run side by side on symbols and are promoted again by ref-to-reg, which leaves no cell but
in one module, where the result of a write is used. The certificate is proved for one loop
linked by hand (`StrataDynTest/DemoteSound/`).

## 9. Dyn programs in Core

A Dyn module whose operations are Core's vocabulary, in Core's control form, becomes a Core
program of unstructured procedures that Core's own type checker accepts. The program runs on
Core's interpreter, and Strata's verifier checks it; its loops keep their invariants. The
stages that take a source language's module to that form (fragments, regions, cases, demotion,
the threading of the heap) are §10. What is here is the target they write into, the
conversion, the run, and the comparison of the verifier's outcomes with an inventory of the
program's sites. No theorem relates a Dyn module's runs to its Core program's yet: the tests run
both on the same inputs and compare what each does. Such a theorem is about the `Core.Program`
the conversion returns (`Lower.toCoreWith`, the entry the others are instances of), read by
Strata Core's semantics; what `pydyn verify-core` does is outside it (below). Such a theorem is
of partial correctness: it speaks of the runs that end, by completing or failing, and of none that
does not. A source whose runs stop at a depth limit with an error a handler can catch, as Python's
`RecursionError`, must make that limit explicit before the conversion, as a depth its functions
count and check, and the pass that makes it so declares it on its stage (`Stage.countingDepth`),
which a later pass's stage keeps only where that pass says so (`Stage.next`'s `keepsDepth`): a
Core procedure recurses without a limit, so the conversion's checked entry (`Lower.toCoreWith`)
refuses a cycle of calls in a module whose stage does not declare it. A depth-first search finds
such a cycle; where it finds none, its order of the functions is checked, each after every
function it calls, and a module whose order fails the check is refused too. Nothing checks the
declaration: it is a premise of every verdict on a module with a cycle of calls. An acyclic chain
of calls longer than the source's limit is not refused.

### The target environment

From a *representation policy*, `#dyn_core_env` generates a Core-shaped environment over a
source environment: Core's vocabulary as Dyn instructions (integers, Booleans, strings, maps
and sequences, an `assert` per kind and an `assume` per justification, choices, universal
quantifiers over the integers or the strings), a datatype for each source
primitive the policy represents by one and an image of each source datatype, with a tester and
a guarded selector per constructor and an initial value where a constructor has no fields, and
the state the policy declares: object types with typed fields, and globals
(`StrataDyn/Core/`). A field is a heap instruction until the heap is threaded; then the state
is *state variables*, read by `varGet` and written by `varSet`: the allocation counter, one
map per field from references to values, and each global. The generator and the conversion refuse a target the admission does not cover: a
mutual group of datatypes, a datatype with parameters, a field that names its own datatype, a field
or a state variable that holds a reference or a closure, a state variable that holds a map keyed by
what may hold a float (Dyn compares such keys by `==`, which no NaN satisfies, and Core by
identity), an object's field without an initial value, and the admission's other checks; a
refused target, or one a later step fails to make, leaves
no declaration. The generator also refuses, before it declares anything, a name the policy would
declare twice and a field that names a datatype declared after its group. The conversion admits the
target it is given again, before it plans. Every instruction has a rule; those
of the quantifiers, of what only a contract, a frame or a havoc of the state applies
(`callState`, `atCall`, `noLoc`, `objLoc`, `anyLoc`, `havocState`, `allocated`), and of `initial`,
`choose`, `seqContains` and `same` are semantic gaps, so a module that applies one does not run
on Dyn's engine; a guarded selector on
another constructor faults, and so does a sequence read out of range.

The policy's names join the last components of what they name (`isInteger`,
`getInteger_value`, `varGet_Cell_value`), so two declarations can get one name. Every one of
them is declared in the target's namespace, beside the vocabulary, so such a policy is refused
where the environment is generated, whatever parts the two names come from. The base's `Except`
keeps the vocabulary's accessors (`core.isOk`, `core.getError_err`) under any target namespace,
and the base's `Unit` has none. The generator
declares the policy with the environment (the instance `Core.Target`), and the conversion reads
it from there, so it is never given another.

### The conversion

`Lower.toCore` takes a stage at the boundary, a checked module with the proof of its shape and
whether an approximation went into it (`Lower.Stage`, whose constructor is its module's own; a chain starts with `Stage.first`, and a
pass makes the next with `Stage.next`, which keeps that flag), and returns the Core program exactly as Core's own
checker returned it (`StrataDyn/Lower/Convert.lean`), with a table of its statements. The boundary is decided where
the conversion takes the module: demoted, but that a quantifier and a loop invariant keep their
regions (`DemotedUnder`, `Core.keepsRegions`); every contract region in Core's control form, no `writes` frame naming a
cell, a `writes` frame only on an extern, whose frame is a premise (a function with a body has
none: nothing would check the body against it), and no `reads` frame (`ContractsPlain`); and
every type of the environment declared by the type adapter (§6). Demotion's output is in the
boundary's control form; its contracts, frames and environment are decided there too.

- One procedure per function but an idle extern (below), its parameters inputs and one output,
  its body one block per block. An extern function is a procedure without a body. A function of the module the caller
  names as *definable* becomes a Core function with a definition, declared without a
  precondition, and a call of it an application after its domain's assertions, the conversion's
  own; one whose paths join with a
  value, which its demoted body keeps in a cell, or none of whose paths returns, stays a
  procedure.
- One command, or a few, per instruction: Core's operators for the vocabulary's, a guarded
  selector as the tester's assertion then Core's unsafe destructor (the guard is the
  conversion's to state, so Core checks none of its own), a sequence's read or update as the
  index's assertion then Core's total `Sequence.select!` or `Sequence.update!`, likewise, a
  helper's function without a precondition, its callers asserting its domain, an assertion and an assumption with
  their kind or justification in the label, a choice as a havoc, a datatype's initial value as
  the constructor its rule returns, a cell as a local, a call as a `call`. `jump` is `goto`, `branch` a conditional `goto`, `unreachable` a false assertion,
  and a return assigns the output, then asserts each checked `ensures` clause, the postcondition's
  own expression (`old` of an `inout` state variable the value at entry): Core's semantics raises
  no event where a body finishes, so this makes the postcondition an event of the body's run at
  each exit; it stays in the `spec`, which callers assume and Strata's verifier also checks.
- A procedure takes the state variables its function uses, itself or through its calls
  (`Lower.stateUse`): an input if it only reads one, `inout` if it writes one. An extern writes
  every state variable but the frozen globals, every field's map included, since it may make an
  object, and no global if its `writes` frame names only objects of its parameters; what a call
  keeps of the field maps the heap threading states after it: each field its frame does not
  name, and each frozen field, at every object allocated before the call (§10).
- A contract becomes the procedure's `spec`: each clause one expression, a branch an `if`,
  "defined and value" where checked, "defined implies value" where free. An assumption in a
  clause, a downcast or a bare fact, is a guard: part of where the clause is defined, read as
  known only past it, so a checked clause fails where a guard on its path fails and a free one
  assumes nothing there. A strict quantifier owes its body's guards at every index; a tolerant
  one holds where they do, its fault parts its antecedent, and one whose body needs what the
  lowering models is refused wherever it stands. A trigger means nothing, to Core, whose
  quantifier holds of its body alone, or to Dyn's engine, which runs no quantifier: it is a hint
  of the instances a prover tries, so neither what it needs nor what it assumes is stated, and a
  gap in one stops no path. The label says what it
  is: `property` for an extern's `requires`, `fault` for the premise of a function with a body,
  `specification` for a `free ensures`; its site, `@requires.0` or `@ensures.0`, is no value's,
  and a `requires` label names its procedure between two `$` before it
  (`fault$.toy.f$@requires.0`), since a call raises the callee's label in the caller's run.
  An `ensures` clause reads the state at the call between `core.callState` and `core.atCall`,
  as its path runs, across branches and joins, but never a map of that state at the call's
  result, which it does not have. A map of that state, or, conservatively, a frozen field's map,
  is only read at a key or passed on, never compared or used as a key, which would observe it at every key; in
  a clause, nor read at a key built from a quantifier's index, which ranges over every address.
- A local is declared where its block defines it in the entry block, and ahead of the entry
  block without a value elsewhere, and for a call's result in the entry block too. A run gives
  a local declared ahead its type's initial value, else its placeholder, which it never reads
  (`Core.placeholders`, `StrataDyn/Lower/Initializer.lean`).
- Each loop invariant of a loop's head (`base.loopInvariant`, **Loop invariants** above)
  becomes an invariant of the head's block, `@[loopInvariant = (e)]`, in order, its region read
  as a checked clause over the state the head is entered in, the same expression a leading
  assertion of the block, so that a run that visits the head raises it, and an entry of the
  program's catalog of invariants (`Converted.invariants`). An assumption in the region, a
  downcast or a bare fact, is a guard, part of where the region is defined, as in a clause: a
  visit where one fails violates the invariant, so the invariant's assertions hold at a visit
  exactly where it does not fail. The heads are the targets of back edges
  (`StrataDyn/Loops.lean`). Who states an invariant is provenance on its annotation
  (`Core.Supplied`), which only the chain's builders of invariants set, and which the conversion
  reads only at the chain's end, from stages it made itself (`Lower.toCoreSupplied`):
  the source, whose invariant is a property under no antecedent, its region read so that no
  downcast decides and no free binder absorbs a gap of the lowering in it; the analysis, or the lowering, whose
  invariant is a fault; and a gap of the lowering, the condition under which it models what
  follows, unmodelled. A generated invariant holds where the gaps before it do. A module that
  did not come through the chain states only the source's invariants (`Lower.toCore`).
- A function without a body is an abstract Core procedure, known only through its contract,
  but one that has no `requires` or `ensures` clause and that no function calls is left out, a
  `writes` frame alone not keeping it: it states nothing and nothing reaches it. Each call of
  one is followed by Strata's marker of a model's call
  (`assume [$__externalAssume_<site>] true`), so a counterexample through the model is not
  reported as a run of the program. Every other procedure has a CFG body and is opaque: its
  callers, too, know it only through its contract, as the encoding of a call means, so a
  counterexample through that contract is a refutation; only a run executes its body.

Names: values, labels and procedures are injective escapes of the Dyn names, and a state
variable's local is a prefix no value's name has, with proofs. Each label is a public map of the
site it is of (`Convert.pointLabel`, `requiresLabel`, `exitLabel`), the label an assertion there
would carry, the statements table saying which there are. Labels are unique across the program: each
starts with its procedure's name and `!`, which no escaped name has bare; a procedure's own
labels are unique within it, and a `requires` label is one per clause in the program, shared
by every call of that clause.

The program comes with the table of its statements (`Converted.statements`): every assertion
and assumption, as a command, a precondition, a postcondition or a loop head's invariant, every
downcast a definition takes as known on the rest of its
path, and a receipt of every downcast a clause, a quantifier's body or an invariant guards,
neither a command of its own. A receipt is trusted nowhere, the region asserting its guard, but
keeps the cast's site for what its class does not establish (a dictionary's keys, an integer's
number), which a consumer of the table checks; a guarded bare fact, which the region checks
wholly, has none. Each says its procedure, its label, whether it asserts under a kind, assumes
under a justification or is a receipt, where it is, the annotation of what it came from, and, of a
check, the gaps its proof may depend on, each by its own check, an assertion of kind unmodelled:
a gap stops every path of Core's that reaches it, where the source's run goes on, so a check whose
proof depends on a gap whose own check fails may hold in Core and fail in the source. A check of
a procedure records the gaps of the procedure and of each procedure it calls, directly or not; a
precondition, those of each caller of its procedure, which asserts it at the call; and a gap's own
check, the others (`Lower.Pipeline.toCore` records them, by procedure and not by path, over the
calls of the source, of the module converted and of the code a pass removes, so a call, the
source's or a fragment's, in a block the lowering drops after a gap still counts). A check of a callee's body is proved for every input its `requires` allows, so a gap on
a caller's path to the call does not weaken it. Where it
is says where the program asserts it and where it assumes it: a precondition is assumed at its
procedure's entry and asserted at each call, a postcondition asserted at its body's exit and
assumed after each call. So what a program trusts is read off this table (and, for a procedure
without a body, off the state variables its signature does not write), not off its labels; of its
path conditions, only a definition's. Beyond the table, a program with a cycle of calls trusts its
stage's declaration that its functions count the depth of their calls (above).

What the conversion refuses, it refuses with a reason (`Convert.Reason`), located at a
function and a point: an operation with no Core form, a float literal, a string literal with a
code point at or above U+30000, which an SMT-LIB string cannot hold, a code pointer or a cell
used as a value, a parameter, a result, a state variable or any value a function holds (a choice,
an initial value, a local of its body or of a region, but a code constant called and a cell made)
of a type that holds a cell or a code pointer (neither has a Core value), or a map keyed by what
may hold a float, at any depth of datatypes' fields, a module with ghosts, a cycle of calls in
a module whose stage does not declare that its functions count their depth (at the checked
entry, above), a function
with a body and a `writes` frame, an extern's `writes` frame of another form than the one the
conversion reads (each entry one block of testers of parameters, `fault` assertions of them and
the base's literals, returning `core.noLoc` or `core.objLoc` of a parameter), a quantifier's body
that calls a function (a binder's region makes no call), a free quantifier whose body needs what
the lowering models, a branch arm that leaves the function,
a loop invariant in a block that is the entry or no loop's head, or whose region needs a
condition of another kind than a fault's to be defined, a region read as an expression with a cycle, a terminator other than a jump, a
branch or `unreachable`, or no value, an operation in a clause that has no expression, the
state at the call read outside an `ensures` clause, or a map of it read at the call's result,
a map of it or a frozen one observed whole, a
`requires` clause or a checked `ensures` clause that needs what the lowering models in a way its
branches do not decide, since a gap in a clause has no check of its own and the clause's check or
assumption would stand for it, and the program Core's checker rejects. A refusal is a reason at a site (`Lower.Located`), the shape
every pass towards Core refuses in.

### Running

A converted procedure runs on Core's interpreter, its choices answered by the same oracle tape
as Dyn's engine (`StrataDyn/Lower/Exec.lean`). The run goes through a wrapper procedure that Core
checks with the program, and uses Core's factory for the program. It is test evidence, never
the verifier's input, and executes its own view of each procedure:

- each loop head's leading assertions are its invariants, the program's own: Dyn's engine skips
  a loop invariant, so where one is false only this run stops, at its label, which the run's view
  says where it is;
- a procedure without a body runs as its contract, its outputs chosen and its postconditions
  assumed;
- a universal quantifier over the integers is decided by its instances where the bound
  variable is used only structurally, or over a range that guards it; another quantifier stops
  the run;
- a map is one canonical term, so that Core's equality of terms is the maps' equality.

A false assumption stops the run as infeasible, as it stops Dyn's engine. A module an
approximation went into is not run. The interpreter's soundness and completeness
theorems are stated for Core's factory, not for this view.

### Verifying, against an inventory of sites

`lake exe pydyn verify-core FILE`, a debugging aid, reads a Core program as Core's printer
writes it and runs Strata's verifier on it by symbolic execution, each loop cut at its head's invariants
(`StrataDyn/Lower/Verify.lean`). It is a report on the printed file, not on the program the
conversion returned: that the file reads back to the same program, and that the verifier's
outcomes establish what Core's semantics says of it, are the printer's, the parser's and the
verifier's to guarantee, and no theorem of the conversion covers them. With `--catalog`, the program's catalog of invariants, it says
of each check of the loop cut which invariant it is of, on entry or maintained from which latch
(`StrataDyn/Lower/Attribution.lean`). With `--sites`, an *inventory* of the program's sites
(`StrataDyn/Lower/Sites.lean`), it compares the outcomes with what the inventory expects: a bare
label not proved, `+label` proved, `=STATUS label` that status, and every obligation it does
not list proved; `#obligations N` pins how many there are. The conversion's labels, and those of
the checks Strata's loop cut adds, named after a head that names its procedure, are unique across
the program; but the verifier may give several results one label, and a result does not say
whose it is, so an entry speaks of all the obligations with its label: listed `k` times, the label must have exactly `k`, each as
expected. The verifier's run is a report (`Verify.Report`: the options, each result or the
error, the attributions, the comparison and its verdict), which the command prints; the exit
status says whether the outcomes match.

## 10. From a source module to Core's form

A source language's checked module reaches the form §9's conversion takes by a chain of passes,
each a Dyn module that runs: its region owners are decided to be those the chain keeps, each
operation becomes the code a table gives it in a Core-shaped target, the facts at its loop heads become their
invariants, cases are lowered, block parameters are demoted to cells, and the heap becomes state
variables. `Lower.Pipeline.run` chains them (`StrataDyn/Lower/Pipeline.lean`) and keeps every
stage it made, each with the proof of its shape and whether an approximation went into it
(`Lower.Stage`). The last is the stage `Lower.toCore` takes, with the functions threading made
that the conversion is to define; `Lower.Pipeline.toCore` composes the chain with the conversion,
those functions offered as definable. A pass that refuses says where and why: a closed reason of
its own (`Lower.Located`), and the chain's error is the sum of them.

`Pipeline.toCore` also checks the statements table of the program it returns against the
program (`Lower.Audit.check`, `StrataDyn/Lower/Audit.lean`): each row has a role the conversion
gives a row of its place, each command's the kind or the justification its label is written for,
and, for the statements the program labels itself, each command (an
assertion, an assumption, a marker, which must assume `true`, or a cover), precondition and
postcondition (checked or free) occurs as often in the table as in the program, by procedure,
kind and label; else it refuses with the mismatch. It checks the catalog of the program's loop
invariants too (`Lower.Audit.checkCatalog`), which a consumer reads by procedure, head and
position: at each entry's position the program's head holds an invariant of the expression the
head asserts under the entry's label, the entry has its row of its supplier, and each invariant
of a head has one entry. Entries are matched to a head's invariants by label and expression, not
by occurrence, so two equal invariants of one head can be exchanged undetected. The table's
domains, definitions and path conditions, which the program does not label, are checked only for
their place and role, and its origins not at all. A bare conversion (`Lower.toCore`) is not
checked: the audit is of the pair a consumer of the table receives, not a refusal of the
conversion's.

### Regions

An operation that owns regions, such as a loop over a collection with its body, has no
first-order code: how often it runs its body, on what, and what it does with the result is its
semantics. The chain lowers no such owner itself: `regions` (`StrataDyn/Lower/Regions.lean`)
admits a module whose bodies own no region but a loop invariant's (below, "Loop heads") and a
`base.old`'s, and refuses any other owner, and a terminal operation with regions, at the first.
A contract's regions are left alone: they are specification, which the conversion reads.

### Fragments

A *fragment* is what one source operation is in the target: an open graph entered with the
operation's operands and left by one exit per outcome, the result's and each successor's
(`StrataDyn/Lower/Fragment.lean`, built with the typed emitters of `Fragment/Build.lean`).
`lower` replaces each operation by its fragment from a table (`Lower.Table`) and reconnects
control, so no instruction keeps a successor (`NoSuccessors`, proved of the result for every
table). A fragment's type also carries that it is *closed*: it defines each value once and uses only
those, its transfers name only its own blocks, never its entry, and its exits, and it never returns
from the function it lands in; so a mistaken table may say what an operation means, but cannot
capture a value or a block of the caller, and its fragment leaves only by a declared exit. A table
that has no fragment of an operation or no image of a type says why as data (`Fragment.Error`, a
closed sum), which the chain's error carries whole. `Lower.Table.ofPolicy` is the table a
language starts from: types by the generator's one rule (`Core.Policy.headOf`: the vocabulary's
own, a source datatype's image, a primitive's representation), the same-shaped target operation
for the base's operations and the source datatypes'; it covers no other operation, and a case
only where its datatype's image declares the source's constructors in the source's order. A
fragment's formals take the operation's operands at their types, mapped, which `lower` checks
of each. A language's fragment may end an arm it does not model with a *gap* (an assertion of
kind `unmodelled`, then the assumption of `false` on the lowering's word that stops the path),
which the policy's table finds in every function it lowers and marks approximate, whatever the
fragments' own flags: an assumption on the lowering's word of a value that may be a literal
`false`: the literal, in its block or another, or a parameter of a block that some jump to it
passes such a value, along a path from the literal, around a loop too. The search may mark a function no run of which assumes `false`, which
only marks more approximate. A stage with one never runs. A `base.old` in an `ensures` clause is
inlined between the marks of the state at the call. In a clause's region, an operation whose
fragment writes is refused (`clauseWrites`): a clause changes no state.

### Loop heads

A fact the lowering checks is an assertion then the assumption of the same condition; at the
head of a loop it is an invariant. `Stage.invariants` makes each fact and each gap among a
head's leading instructions, after the source's loop invariants, a loop invariant
(`base.loopInvariant`, §4): its region computes the condition apart from the block, a gap's
with every leading computation since the gap before it, so that a computation that faults
before the gap is reached still fails first; its annotation says who states it, the analysis
or the lowering (`Core.Supplied`), every other the source. A head is the target of a back edge,
as mainline's loop analysis finds it, the same heads the conversion reads. A source's loop
invariant at a head that stays one keeps its region through every stage: the regions pass keeps
it, the lowering lowers it as a clause's and refuses a `base.old` or a write in it, case
lowering lowers its control, demotion keeps it first in its block and has it read a demoted
parameter from its cell, and threading threads it as a contract's region. Where the lowering
drops every block a head's back edges leave from, which a gap cuts off, the head is no loop's
any more, and `Stage.unlooped` makes each of its invariants the check it still is where the
block is entered: its region spliced into the body and the property it returns asserted. It
refuses one whose region would mean other than a specification there (`notSpecInLostHead`): an
assumption, a choice, a call, a write, an allocation, a reading of the state at a call or its
havoc, or a free binder, at any depth. `Pipeline.toCore`, the one public way to the conversion
that reads who states an invariant, checks that the program holds each of the source's
invariants the lowering kept as the source's: an invariant by its catalog entry and its row,
a lost head's check by its assertion's row, and never in the catalog.

### Cases and demotion

Mainline's case lowering (§7) and demotion (§8), as stages: the target's policy names the testers
and guarded selectors cases apply, and a demoted cell first holds its type's placeholder, a
value no run reads (`Core.placeholders`): for a reference type, its constructor at address `0`.
So whether the module makes a reference from an address is decided before demotion, and the
demoted stage carries it (`Padded`).

### The heap

`Stage.thread` replaces each heap instruction by reads and writes of the state variables, the
allocation counter and one map per field, and states what Core cannot see across a call or a
loop. Assumed, and listed in the statements table of §9, each a premise of a kind of the
registry (`Lower.Premise`), which says what discharges it, and named after what it speaks of and
its kind:

* after a call of an extern, as its specification: that the counter did not go down and the
  result's references are allocated (`next.reply`, `allocated.reply`); that every object
  allocated before it keeps each field its `writes` frame does not name, only where the frame's
  tests hold (`<T_f>.frame`); and that it keeps each field the policy makes *frozen*
  (`Core.Policy.Object.frozen`) whatever its frame (`<T_f>.frozen`). The first is
  the image of the typed semantics' law of a reply, which holds of every extern: a reply changes
  only the object store, keeps every older object and returns fresh plain data. That law comes,
  for an SDK model, from the assumptions about the SDK and the model's contract, and for a summary
  of a built-in, from the summary being true, as does the frame. The law says nothing of fields,
  so the last rests on the policy, which may freeze only fields no extern writes at an object it
  did not make: for an SDK extern, the SDK law's frozen-parts clause, at the fields the policy
  names; for a built-in's summary, a property of the built-in that the proof owes.
  All three are stated at each call, not as
  a free `ensures` of the extern, since the conversion's rule for a map of the state at the call
  refuses the quantified clause;
* on the lowering's word: after a call of a function with a body that may allocate, that the
  counter did not go down (`next.call`); after a `core.havocState`, the policy's own summary of an
  operation, that the counter did not go down and the frozen fields are kept (`next.havoc`,
  `<T_f>.havoc`); and at an entry's start, that the counter is not negative and what it is given is
  allocated (`next.start`, `allocated.start`).

The tests of the chain's stages check that every assumption on the lowering's word in what it
emits is a gap's, after its own check, or names a kind of the registry
(`Lower.Audit.checkPremises`). Checked, as the invariant of the
loop's head: that every object allocated on entry keeps each field but those the loop writes.
A frozen global (`Core.Policy.Global.frozen`) is one no extern is given to write.
What a value's references are is a function per type, made once and named apart from the
module's functions, which the conversion defines. A target without object types has no counter,
no value holds a reference, and nothing of either is stated; its globals' equations after a call
still are. Threading picks the state variables by role, the counter, the fields' maps and the
globals, never by name. A module that states `core.havocState` itself, or applies
`core.allocated`, which Dyn's engine does not run, is approximate once threaded, since threading
interprets either for verification only.

Refused, where threading cannot keep its promise: a module that writes the counter or a field's
map itself; one that makes a reference from an address, which names no object (a heap read there
faults, a map read does not), checked before demotion adds its placeholders. For a module
demoted outside the pipeline, the check cannot tell a placeholder from a forged reference and
refuses either. Also refused: a function with a body and a `writes` frame, which nothing checks
against its body; a write of a frozen field at an object other than one its block made before it
with no call between, which would break the premise above;
`core.allocated` other than as what an assumption assumes, since its fact may say less than the
operation; a module with ghosts. A clause that reads at the call what that state does not name
the conversion refuses (§9).

Not here: a theorem relating a source module's runs to the last stage's; the tests run each
stage against the source, and the last against its Core program.
