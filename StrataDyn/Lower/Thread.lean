/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Lower
public import StrataDyn.Lower.Fragment
public import StrataDyn.Lower.Frames
public import StrataDyn.Lower.Initializer
public import StrataDyn.Lower.Premises
public import StrataDyn.Lower.Invariants
public import StrataDyn.Core.Table
public import StrataDyn.Lower.Shape
public import StrataDyn.Lower.State
public import StrataDyn.Build.Straight
public import StrataDyn.Uses
public import StrataDyn.Util.Suffixes
public import StrataDyn.Demote
public import StrataDyn.Traverse
public import StrataDyn.Core.Heap
public import Std.Data.HashMap
import StrataDyn.Env.WF
import all StrataDyn.Core.Vocab

set_option autoImplicit false

/-!
# Thread: the heap as one map per field

A lowered module keeps its heap instructions (`StrataDyn/Core/Heap.lean`): no function names
the heap.  `Stage.thread` stands in for what a back end with a heap would do with them, on the
demoted module, just before the conversion to Core: each heap instruction becomes reads and
writes of **state variables**, the map of its field, from references to the field's values,
and the allocation counter.

* `heapGet_T_f(r)` is `mapSelect(varGet_T_f, r)`;
* `heapSet_T_f(r, v)` is `varSet_T_f(mapUpdate(varGet_T_f, r, v))`;
* `heapNew_T` takes the reference at the counter's next address, adds one to the counter, and
  writes each field's map at the reference with the initial value of the field's type
  (`Core.Policy.initializer`).

And `core.havocState`, the state after an operation of which nothing is known, the policy's own
summary of it, chooses what such an operation may change: the counter, assumed not below what it
was; the map of every field, a frozen one (`Core.Policy.Object.frozen`) assumed kept at every
object allocated before, since the operation may make an object of the type; and every global
that is not frozen (`Core.Policy.Global.frozen`).  Both assumptions are premises on the
lowering's word (`Lower.Premise.havoc`).  A call of a function without a body keeps the frozen
fields as a premise of its specification (`Lower.Premise.frozen`), which rests on the policy:
it may freeze only fields that no extern writes at an object that the extern did not make.
So the module's own code writes a frozen field only where it makes the object: a write at an
object other than one its block made before it, with no call between, is refused.

Each is straight-line code in the instruction's place, in a body or a contract's region; the
result keeps its name.  And `core.kept` and `core.keptFrozen`, the checks the lowering ends a
body's exits with (`Lower.policyFrames`), are assertions in their place of what the body keeps,
against the maps and the globals as it reads them where the body starts (`frameChecks`).

The shape contract: Thread takes a demoted module in which no
instruction writes the counter or reads or writes a field's map, and gives a module without
heap instructions, demoted but that the quantifiers it states keep their regions (`Threaded`),
decided on the output: the stage the conversion to Core takes (`Threading.boundary`), with the
functions of the facts it made (`Threading.facts`).  A read of the counter is allowed: it is how
a contract says that an address is new.  A threaded module runs on the rules as the module
before it does, over the state variables' parts of the world.  A read at an address nothing
allocated would give the field's initial value there, where the heap instruction faults; so a
module that makes a reference from an address is refused, before demotion adds its placeholders
(`Padded`, `Core.placeholders`), which no run reads.  Every other reference a run reads is one an
allocation made, a parameter's, a call's result, or read from where one of those went (a field,
a global, a datatype's field): an entry and a call assume the first three allocated, and the
rest hold of the heap's invariant, which a source keeps by construction and Core only
over-approximates.  The policy is the target's (`Core.Target`).  The rule that a clause reads the
state at the call only at what that state names is the conversion to Core's alone (`Convert`,
what each value is built from), which reads what threading writes there.

`Lower.stateUse` (`StrataDyn/Lower/State.lean`) then says what the conversion to Core needs and
nothing of objects: the state variables, and for each function those it reads and those it
writes, itself or through the functions it calls.  Threading leaves exactly those: it writes a
map only where the module's heap instructions or havocs did.
-/

namespace Strata.Dyn

public section

variable {env : Env Unit} [base ≼ env] [Core.Vocab.env ≼ env] [Core.Target env] {α : Type}

/-- The type `raw` of `env`. -/
private def typeOf (env : Env Unit) (raw : TypeExpr.Raw) : Except String (TypeExpr env) :=
  match TypeArg.check? env #[] raw with
  | some ⟨.type, t⟩ => pure t
  | _ => throw "a type Thread needs is not a type of the environment"

namespace Lower

/-- Why `Stage.thread` refuses a module. -/
inductive Thread.Reason where
  /-- The module applies `op`, which only threading writes: a write of the allocation counter,
  or a read or a write of the map of a field. -/
  | heapVarOp (op : Name)
  /-- A contract's region applies `core.allocated`, whose fact is a function a clause cannot
  call. -/
  | allocatedInContract
  /-- A body applies `core.allocated` other than as what an assumption assumes: its fact may say
  less than the operation, which is safe to assume and not to assert or compute with. -/
  | allocatedNotAssumed
  /-- The target has no allocation counter and the module applies `core.havocState` in a region
  a logical binder, a loop invariant or a clause evaluates.  There threading puts a unit constant
  in its place, which writes nothing a check of a region's writes refuses, so what the region
  checks after the havoc would decide a region the havoc leaves unsupported. -/
  | havocInRegion
  /-- The module applies `op`, the constructor of a reference type, making a reference from an
  address: threading reads a field's map at any reference, and a made-up one names no object
  the heap has.  Decided before demotion adds its placeholders (`Padded`). -/
  | forgedReference (op : Name)
  /-- A function with a body has a `writes` frame that is not written empty, `writes()`, which
  nothing checks its body against. -/
  | uncheckedFrame
  /-- A function with a body and an empty `writes` frame calls `callee`, which has no frame
  written empty: Thread checks the body's frame only where each function it calls has one. -/
  | frameCallee (callee : Name)
  /-- A function with a body and an empty `writes` frame calls a code pointer that is no code
  constant, whose callee and frame nothing names. -/
  | frameIndirect
  /-- A function with a body and an empty `writes` frame returns other than by a jump to its exit,
  an arm of a branch say, where Thread does not check the frame. -/
  | frameExitArm
  /-- The module applies `op`, which writes a frozen global: the policy says nothing changes one,
  and a frame states nothing of it. -/
  | frozenGlobalWrite (op : Name)
  /-- The module applies `op`, which writes a frozen field, at an object the function does not
  make (`Code.origin`): the policy says nothing changes a frozen field of an object that exists,
  which a caller assumes of a call. -/
  | frozenFieldWrite (op : Name)
  /-- The module applies `op`, a write of a frozen field (`Core.Policy.Object.frozen`), at an
  object other than one its block made before it with no call between: every call of an extern
  and every havoc of the state takes each frozen field of an object that exists as kept, a
  premise the module's own code would break. -/
  | frozenWrite (op : Name)
  /-- A function whose exits check what it keeps (`core.kept`, `core.keptFrozen`) leaves its body
  by an exit that does not end with the check: what its callers would assume of it, unchecked
  there. -/
  | exitUnchecked
  /-- The module applies `op`, a check of what a body keeps, other than where the lowering puts
  the one a function's frame asks (`Lower.policyFrames`): last in a block that leaves the body by a
  jump to its exit, `core.kept` in a body whose frame is written empty and `core.keptFrozen` in one
  without a frame. -/
  | misplacedFrameCheck (op : Name)
  /-- The code threading writes over the target cannot be built: the target lacks an
  operation, a type or an initial value the policy names, for this reason. -/
  | emit (message : String)
  /-- What a checked, demoted module cannot have: a value without a type, a frame naming a
  parameter a call does not pass, `core.allocated` of other than one type and one value. -/
  | internal (what : String)
  /-- The module has ghosts, whose regions threading does not read. -/
  | ghosts
  /-- The threaded functions are not well formed. -/
  | illFormed (functions : Array Name)
  /-- The result is not demoted, or a heap instruction remains. -/
  | notThreaded
deriving BEq

/-- `r` as a sentence. -/
def Thread.Reason.text : Thread.Reason → String
  | .heapVarOp op => s!"{op.escaped} writes the allocation counter or reads or writes a \
      field's map, which only threading does"
  | .allocatedInContract =>
    "core.allocated in a contract's region: a clause cannot call the function of it"
  | .allocatedNotAssumed => "core.allocated is used other than as what an assumption assumes"
  | .havocInRegion => "core.havocState in a region a binder, a loop invariant or a clause \
      evaluates, on a target without an allocation counter, where threading keeps nothing of it"
  | .forgedReference op => s!"{op.escaped} makes a reference from an address, which names no \
      object the heap is known to have"
  | .uncheckedFrame =>
    "a function with a body has a writes frame that is not written empty, which nothing checks"
  | .frameCallee callee =>
    s!"a function with an empty writes frame calls {callee.escaped}, which has no empty frame"
  | .frameIndirect => "a function with an empty writes frame calls a code pointer it does not name"
  | .frameExitArm => "a function with an empty writes frame returns other than by a jump to its exit"
  | .frozenGlobalWrite op => s!"{op.escaped} writes a frozen global, which nothing may change"
  | .frozenFieldWrite op => s!"{op.escaped} writes a frozen field of an object the function does \
      not make, which nothing may change"
  | .frozenWrite op => s!"{op.escaped} writes a frozen field of an object other than one its \
      block made before it with no call between"
  | .exitUnchecked => "a function whose exits check what it keeps leaves by one that does not"
  | .misplacedFrameCheck op => s!"{op.escaped} checks what a body keeps other than last before a \
      jump to the exit of a body whose frame asks it"
  | .emit message => s!"the target cannot take what threading writes: {message}"
  | .internal what => s!"internal: {what}"
  | .ghosts => "ghosts are not threaded"
  | .illFormed fs => s!"the result is not well formed: {", ".intercalate (fs.toList.map (·.escaped))}"
  | .notThreaded => "the result is not demoted, or a heap instruction remains"

instance : ToString Thread.Reason := ⟨Thread.Reason.text⟩

/-- The code threading writes over the target is built in `Except String`, which fails only
where the target lacks what the policy names. -/
private instance : MonadLift (Except String) (Except Thread.Reason) := ⟨(·.mapError .emit)⟩

/-- Whether `name` is what only Thread may emit: a write of the allocation counter, or a read
or a write of the map of a field. -/
private def isHeapVarOp (name : Name) : Bool :=
  let policy := Core.Target.policy env
  policy.counter?.any (name == policy.varSetName ·) ||
    policy.fieldVars.any fun g => name == policy.varSetName g || name == policy.varGetName g

/-- Whether `name` is what threading replaces: a heap instruction of the target's policy,
`core.havocState`, `core.allocated`, or a check of what a body keeps (`core.kept`,
`core.keptFrozen`). -/
def isHeapOp (name : Name) : Bool :=
  ((Core.Target.policy env).heapOp? name).isSome || name == Core.Vocab.havocState.name ||
    name == Core.Vocab.allocated.name || name == Core.Vocab.kept.name ||
    name == Core.Vocab.keptFrozen.name

/-- The shape threading establishes: demoted, the logical binders keeping their regions (the
quantified frames and invariants it states), and no instruction of a body or a contract is a
heap instruction, `core.havocState`, `core.allocated`, `core.kept` or `core.keptFrozen`
(`isHeapOp`). -/
@[expose] def Threaded (m : Module.Raw env α) : Prop :=
  DemotedUnder Core.keepsRegions m ∧
    (m.funcs.any fun (fn : Func env α) => fn.applies (isHeapOp (env := env))) = false

instance (m : Module.Raw env α) : Decidable (Threaded m) :=
  inferInstanceAs (Decidable (DemotedUnder Core.keepsRegions m ∧ _ = false))

/-- What replaces the heap instruction `op` on objects of the type `o`: instructions of one
block, over placeholders for the instruction's operands, with the placeholders and the value
that stands for the instruction's result. -/
private def replacement (o : Core.Policy.Object) (op : Core.Policy.HeapOp) :
    Except String (Build.Straight env (Array ValId × ValId)) := do
  let policy := Core.Target.policy env
  let stem (s : String) : Name := .str .base s
  let ref := o.refType policy
  let refType ← typeOf env ref
  let var (g : Core.Policy.Global) := do
    return (stem g.name, ← Build.emitter env (policy.varGetName g) #[],
      ← Build.emitter env (policy.varSetName g) #[])
  let unit := stem "u"
  match op with
  | .get f =>
    let (x, get, _) ← var (o.fieldVar policy f)
    let select ← Build.emitter env Core.Vocab.mapSelect.name #[ref, f.type]
    Build.straight do
      let r ← Build.freshVal (stem "ref") refType
      return (#[r.id], ← select (stem "v") #[← get x #[], r.id])
  | .set f =>
    let (x, get, set) ← var (o.fieldVar policy f)
    let update ← Build.emitter env Core.Vocab.mapUpdate.name #[ref, f.type]
    let fieldType ← typeOf env f.type
    Build.straight do
      let r ← Build.freshVal (stem "ref") refType
      let v ← Build.freshVal (stem "v") fieldType
      return (#[r.id, v.id], ← set unit #[← update x #[← get x #[], r.id, v.id]])
  | .new =>
    let (next, getNext, setNext) ← var Core.Policy.counterVar
    let ctor ← Build.emitter env (o.refCtor policy) #[]
    let add ← Build.emitter env Core.Vocab.add.name #[]
    let fields ← o.fields.mapM fun f => do
      let (x, get, set) ← var (o.fieldVar policy f)
      let some initial := policy.initializer env (← typeOf env f.type)
        | throw s!"the type of the field {f.name} of {o.name} has no initial value"
      return (x, get, set, ← Build.emitter env Core.Vocab.mapUpdate.name #[ref, f.type], initial)
    Build.straight do
      let n ← getNext next #[]
      let r ← ctor (stem "ref") #[n]
      discard <| setNext unit #[← add next #[n, ← Build.emitConst (stem "one") (.int 1)]]
      for (x, get, set, update, initial) in fields do
        discard <| set unit #[← update x #[← get x #[], r, ← initial]]
      return (#[], r)

/-- The assumption of the premise `p` (`Lower.Premise`) of what `subject` names: under `p`'s
justification, named after both. -/
private def assumes (env : Env Unit) [base ≼ env] (p : Premise) :
    Except String (Name → ValId → BuildM env Unit ValId) := do
  let assume ← Build.emitter env p.justification.insn #[]
  return fun subject cond => assume (p.name subject) #[cond]

/-- The assumption of the premise `p` that the counter `hi` is not below `lo`, the comparison
named after a stem. -/
private def counterAtLeast (env : Env Unit) [base ≼ env] [Core.Vocab.env ≼ env] (p : Premise) :
    Except String (String → ValId → ValId → BuildM env Unit ValId) := do
  let le ← Build.emitter env Core.Vocab.le.name #[]
  let assume ← assumes env p
  return fun stem lo hi => do
    assume (.str .base Core.Policy.counterVar.name) (← le (.str .base stem) #[lo, hi])

/-- The counter's reader and the assumption of the premise `p` that it did not go down
(`counterAtLeast`), if the target's policy has objects, whose allocation counter it is; none if
it has none, and then no value holds a reference and nothing is allocated. -/
private def counterOps (p : Premise) :
    Except String (Option ((Name → Array ValId → BuildM env Unit ValId) ×
      (String → ValId → ValId → BuildM env Unit ValId))) := do
  let policy := Core.Target.policy env
  let some counter := policy.counter? | return none
  return some (← Build.emitter env (policy.varGetName counter) #[], ← counterAtLeast env p)


/-! ## Facts about the references a value holds

Nothing but its type says which references a value holds: a reference is one, and a value of
a datatype holds those of its fields, under the constructor that has them.  So what Thread
states of the references a value holds is a **function by type**, with a definition, which
the conversion to Core makes a Core function (`Threading.facts`, offered as definable): for a
reference type the fact
itself, for a datatype a case on its constructors that applies the functions of its fields'
types, and nothing for a type that holds no reference.  The elements of a sequence and the
values of a map are not looked into, since that would take a quantifier.

The one fact is `allocated_T(v, next)`: each reference `v` holds is **allocated** under the
counter `next`, its address at least zero and below it.  The functions are made once per type,
by the whole type, and each is named after it, numbered apart from every function the module
has or threading made before: the name is for a reader, the set of them is what threading
returns. -/

/-- A type as a part of a name: its heads' last components, in order. -/
private def typeStem (t : TypeExpr.Raw) : String :=
  t.fold (fun i => s!"v{i}")
    (fun h args => "_".intercalate (Core.Policy.lastComponent h :: args.toList))
    (fun elems => "_".intercalate elems.toList)

/-- The constructors of the datatype `h` of `env`, each by its last component with the names of
its fields; none for another type. -/
private def constructors (env : Env Unit) (h : Name) : Array (String × Array String) := Id.run do
  for e in env.entries do
    let .data g := e | continue
    for d in g.members do
      if d.decl.name == h then
        return d.ctors.map fun c => (Core.Policy.lastComponent c.name, c.args.map (·.name))
  return #[]

/-- A call of the function `f`, which takes `params` and returns a Boolean, as the builder
makes it. -/
private def callOf (env : Env Unit) [base ≼ env] (f : Name) (params : Array TypeExpr.Raw) :
    Except String (Name → Array ValId → BuildM env Unit ValId) := do
  let bool : TypeExpr.Raw := .app Base.Bool.name #[]
  let code ← typeOf env (.app Base.Fn.name #[.list params, bool])
  let call ← Build.emitter env (Base.callCode.ref (e := env)).name #[.list params, bool]
  return fun stem args => do call stem (#[← Build.emitFunc f code] ++ args)

/-- The functions made so far: by type, its function, none while it is made or if the type
holds no reference; the names taken, the module's functions' and those made; and the functions
made. -/
private structure Facts (env : Env Unit) where
  made : Array (TypeExpr.Raw × Option Name) := #[]
  taken : Std.HashSet Name := {}
  funcs : Array (Func env Unit) := #[]

private abbrev FactM (env : Env Unit) := StateT (Facts env) (Except Thread.Reason)

/-- `n`, or `n` numbered by the least number that makes it no name of `taken`. -/
private def freshName (taken : Std.HashSet Name) (n : Name) : Name :=
  if !taken.contains n then n
  else ((List.range (taken.size + 1)).map (Name.num n)).find? (!taken.contains ·) |>.getD n

/-- How deep `allocatedFunctionAt` may go for `τ`: one more than the size of `τ`, times one more
than the size of every field of `env`'s datatypes, each size counting variables, applications
and lists. -/
private def depthFor (env : Env Unit) (τ : TypeExpr.Raw) : Nat :=
  let size (t : TypeExpr.Raw) : Nat :=
    t.fold (fun _ => 1) (fun _ args => args.foldl (· + ·) 1) (fun es => es.foldl (· + ·) 1)
  let fields := env.entries.foldl (init := 0) fun n e => match e with
    | .data g => g.members.foldl (init := n) fun n d => d.ctors.foldl (init := n) fun n c =>
        c.args.foldl (init := n) fun n p => n + size p.type.toRaw
    | _ => n
  (size τ + 1) * (fields + 1)

/-- The function `allocated_T` for values of the type `τ`, made if it is not yet; none if such
a value holds no reference.  A type met again inside its own function holds none there,
which only weakens what the function says.

Making it makes those of its fields' types first, each a type not being made yet, at most
`fuel` deep.  The types being made at once are distinct, but nothing else bounds how many: a
datatype that recurses at other arguments than its parameters can reach very many types through
its fields, infinitely many if they grow.  A chain deeper than `fuel` is refused, as internal:
none of the pipeline's datatypes recurses so, but such a datatype can be refused where the
recursion would have ended. -/
private def allocatedFunctionAt (fuel : Nat) (τ : TypeExpr.Raw) : FactM env (Option Name) := do
  let policy := Core.Target.policy env
  if let some (_, made) := (← get).made.find? (·.1.beq τ) then return made
  let fuel + 1 := fuel
    | throw (.internal s!"the fields' types of allocation facts nest too deep at {typeStem τ}")
  let name := freshName (← get).taken (policy.targetName s!"allocated_{typeStem τ}")
  modify fun s => { s with made := s.made.push (τ, none), taken := s.taken.insert name }
  let stem (s : String) : Name := .str .base s
  let extra : Array (String × TypeExpr.Raw) := #[("next", Core.Policy.counterVar.type)]
  let body? : Option (ValId → Array ValId → BuildM env Unit Unit) ←
    match policy.objects.find? fun o => (o.refType policy).beq τ with
    | some o =>
      let addr ← Build.emitter env (policy.selectorName ("ref" ++ o.name) "addr") #[]
      let le ← Build.emitter env Core.Vocab.le.name #[]
      let lt ← Build.emitter env Core.Vocab.lt.name #[]
      let and ← Build.emitter env Core.Vocab.boolAnd.name #[]
      pure <| some fun v ps => do
        let a ← addr (stem "addr") #[v]
        let lo ← le (stem "lo") #[← Build.emitConst (stem "zero") (.int 0), a]
        Build.Raw.ret (← and (stem "allocated") #[lo, ← lt (stem "hi") #[a, ps.getD 0 v]])
    | none =>
      let .app h args := τ | pure none
      let mut arms := #[]
      for (ctor, fields) in constructors env h do
        let mut parts := #[]
        for field in fields do
          let .ok (σ, select) := Build.op env (policy.selectorName ctor field) args | continue
          if let some g ← allocatedFunctionAt fuel σ.toRaw then
            parts := parts.push (select, ← callOf env g (#[σ.toRaw] ++ extra.map (·.2)))
        unless parts.isEmpty do
          arms := arms.push (← Build.emitter env (policy.testerName ctor) args, parts)
      if arms.isEmpty then pure none else
      let and ← Build.emitter env Core.Vocab.boolAnd.name #[]
      pure <| some fun v ps => do
        for (tester, parts) in arms do
          let here ← Build.Raw.freshLabel "holds"
          let other ← Build.Raw.freshLabel "other"
          Build.Raw.branch (← tester (stem "is") #[v]) (Build.Raw.goto here) (Build.Raw.goto other)
          Build.Raw.startBlock here
          let facts ← parts.mapM fun (select, call) => do
            call (stem "allocated") (#[← select (stem "field") #[v]] ++ ps)
          let all ← (facts.extract 1).foldlM (fun all f => and (stem "all") #[all, f])
            (facts.getD 0 v)
          Build.Raw.ret all
          Build.Raw.startBlock other
        Build.Raw.ret (← Build.emitConst (stem "holds") (.bool true))
  let some body := body? | return none
  let type ← typeOf env τ
  let params ← extra.mapM fun (x, t) => do return (x, ← typeOf env t)
  let built := Build.run name Base.Bool () do
    let v ← Build.freshVal (stem "v") type
    let ps ← params.mapM fun (x, t) => Build.freshVal (stem x) t
    Build.Raw.startBlock (← Build.Raw.freshLabel "entry") (#[v] ++ ps)
    body v.id (ps.map (·.id))
  match built with
  | .ok (fn, ()) =>
    modify fun s => { s with
      made := s.made.map fun (t, n) => if t.beq τ then (t, some name) else (t, n)
      funcs := s.funcs.push fn.val }
    return some name
  | .error e => throw (.emit s!"the function {name.escaped}: {e}")

/-- `allocatedFunctionAt`, as deep as `depthFor` bounds. -/
private def allocatedFunction (τ : TypeExpr.Raw) : FactM env (Option Name) :=
  allocatedFunctionAt (depthFor env τ) τ

/-! ## What a call leaves known

Each assumption Thread states below is a premise of its kind (`Lower.Premise`), named after what
it speaks of and the kind: `next.reply`, `<T_f>.frozen`, so that the statements table lists it
with what a verdict trusts, and what discharges it.

**A function without a body** is all a caller knows of a call of it, and its procedure takes
`inout` the map of every field, a frozen one too, since it may make an object of the type
(`stateUse`).  So after each call of one in a body Thread states, as assumptions of its
specification:

* that the **counter** did not go down (`Premise.reply`);
* that every object allocated before the call keeps each **frozen field**
  (`Core.Policy.Object.frozen`), whatever its frame (`keptFields`, `Premise.frozen`).  It is
  stated at each call, not as a free `ensures` of the extern, since the conversion's rule for
  reading a map of the state at the call refuses the quantified clause (the map of the state at
  the call read at a reference made of the quantifier's index);
* the **frame** (`Premise.frame`): for each field that is not frozen, one quantified
  equation of its map before and after the call, that every object allocated before the call
  keeps the field (`keptEverywhere`), whatever holds it.  A frame that names objects
  (`framed`) leaves every field alone at an object it does not name, so the equation excepts
  the objects of the values passed at the positions it names; a frame whose regions assert
  their domain holds only where it is defined, so each equation is stated under the frame's
  tests of the values passed, and so is one for each global that is not frozen, which no
  frame names; a function without a frame, or with one that Thread cannot read as a list
  of objects, may write every field and global that is not frozen, and gets no equation;
* the **representation invariant** of the result (`Premise.reply`): each reference it holds is
  allocated under the counter after the call.

**A function with a body** that may raise the counter (`raisesCounter`) takes it `inout`,
and a caller knows nothing of what it did but what it keeps.  After each call of one Thread
states that the counter did not go down, on the lowering's word (`Premise.call`), and, where its
exits check them, its frame of the frozen fields (`Core.Policy.Object.frozen`): every object
allocated before the call keeps each (`Premise.keptFrozen`).  The lowering ends each exit of such
a body that a function of the module calls with the check `core.keptFrozen` (`Lower.policyFrames`,
`Lower.checkExits`), routing branch-arm exits through checked jumps; only a caller relies on that frame, so a
body that no function calls checks none.  Its allocations write every field's map, so its
procedure takes even a frozen one `inout`.  That its code writes no frozen field of an object that
exists Thread decides, refusing a write of one at an object the function does not make
(`frozenFieldWrite`), and one at an object other than one its block made before it with no call
between (`frozenWrite`); and it writes each check out (`frameChecks`): it snapshots the counter and
each frozen field's map where the body starts, and asserts in the check's place, of kind `fault`,
that every object allocated before it started keeps each: the policy's claim that nothing changes
a frozen field of an object that exists, rechecked.  Every later frame equation speaks of the
counter at its call.

**A function with a body and a `writes` frame written empty** (`checksFrame`,
`Func.IsCheckedBody`) has each of its exits ended by the check `core.kept` too, which Thread writes
out the same way, of every field and of each global that is not frozen: a failure is the
function's own claim, which a caller assumes, not holding.  A frozen global no module writes
(`frozenGlobalWrite`).  A caller states that frame after each call of it, as the specification of
an extern of that frame, the frozen fields and every global with the other fields: what the
callee's exits check (`Premise.kept`).  Its frame is then consumed, so the conversion to Core never
meets it; the caller states too that the counter did not go down (`Premise.call`).  Each function
such a body calls, by a code constant (`frameIndirect`), must have an
empty frame itself, an extern's or a body's, written empty (`frameCallee`), or no check past the
call would hold; it returns only by a jump to its exit (`frameExitArm`), and each of its exits
ends with its check (`exitUnchecked`), which is where the frame is checked, before any caller
states it.  A check anywhere else is refused (`misplacedFrameCheck`).  `callFrame` says what each
call keeps.

An object the call allocates is not constrained: the frame's equations speak only of a
reference allocated under the counter before the call.  And a function Thread is told is an
**entry** starts by assuming the invariant of what it is given, on the lowering's word
(`Premise.start`): the counter is not negative, and each reference its parameters hold is
allocated.  A function with a body and a `writes` frame that is not empty is refused
(`uncheckedFrame`), as the conversion to Core refuses it: its frame would be a claim about the
body that nothing checks. -/

/-- Whether the frame names no object and holds under no test: it says the function changes no
object that exists when it is called and no global. -/
private def Frame.isEmpty (f : Frame) : Bool := f.named.isEmpty && f.tests.isEmpty

/-- Whether `fn` has a body and a `writes` frame written empty (`Func.IsCheckedBody`), which its
exits check and Thread states after each call of it. -/
private def checksFrame (fn : Func env α) : Bool := decide fn.IsCheckedBody

/-- Which parts of the state a call keeps at every object allocated before it: the frozen
fields, the fields that are not frozen, and each global that is not frozen. -/
private structure Keeps where
  frozen : Bool
  unfrozen : Bool
  globals : Bool

/-- Whether `k` keeps the field `f` of the objects of the type `o`. -/
private def Keeps.field (k : Keeps) (o : Core.Policy.Object) (f : Core.Policy.Field) : Bool :=
  if o.frozen.contains f.name then k.frozen else k.unfrozen

/-- What `fn`'s exits check (`Lower.policyFrames`), with the check: every field and each global
that is not frozen for a body whose frame is written empty, `core.kept`; each frozen field for a
body without a frame that applies `core.keptFrozen`; none for any other. -/
private def exitKeeps (fn : Func env α) : Option (Keeps × Name) :=
  if checksFrame fn then
    some ({ frozen := true, unfrozen := true, globals := true }, Core.Vocab.kept.name)
  else if !fn.extern && fn.contract.writes.isNone &&
      fn.applies (· == Core.Vocab.keptFrozen.name) then
    some ({ frozen := true, unfrozen := false, globals := false }, Core.Vocab.keptFrozen.name)
  else none

/-- Whether every block of `fn`'s body that leaves it does so by a jump to its exit
(`exitsByJump`) right after `op`, its last instruction: the check of what `fn` keeps. -/
private def exitsCheck (op : Name) (fn : Func env α) : Bool :=
  exitsByJump fn && fn.blocks.all fun b =>
    (exitJump? b).isNone || b.instrs.back?.any (·.applies (· == op))

/-- What Thread states a call leaves alone, besides the counter: the objects it may write and
the tests it holds under (`frame`), what it keeps at every other object allocated before it, and
the premise each statement of it is (`Lower.Premise`): an extern's frame (`Premise.frame`), a
checked body's (`Premise.kept`), or a body's frame of the frozen fields, which its exits check
(`Premise.keptFrozen`). -/
private structure CallFrame where
  frame : Frame
  keeps : Keeps
  premise : Premise

/-- What Thread states a call of `fn` leaves alone (`CallFrame`).  An extern's frame that Thread
reads (`framed`) keeps the fields that are not frozen, and, where it holds only under tests, each
global that is not frozen; what every extern keeps of the frozen fields Thread states beside it
(`aroundCall`); a body whose frame
is written empty (`checksFrame`) keeps every field and each such global; both are
specifications.  One without a frame that may raise the counter (`raises`) and whose exits check
the frozen fields (`exitKeeps`), as the lowering checks those of a body a function of the module
calls, keeps them, by the lowering's rule.
What a body keeps its exits check (`frameChecks`), and Thread refuses a body whose exits do not
all (`exitUnchecked`).  None for any other. -/
private def callFrame (raises : Bool) (fn : Func env α) : Option CallFrame :=
  let empty : Frame := { named := #[], tests := #[] }
  if fn.extern then
    (framed fn).map fun frame =>
      { frame, keeps := { frozen := false, unfrozen := true, globals := !frame.tests.isEmpty }
        premise := Premise.frame }
  else (exitKeeps fn).bind fun (keeps, _) =>
    if checksFrame fn then some { frame := empty, keeps, premise := Premise.kept }
    else if raises then some { frame := empty, keeps, premise := Premise.keptFrozen }
    else none

/-- What Thread reads off a function's body, once: each value's type, the instruction that
makes each value an instruction makes, and the function each code constant names. -/
private structure Scope (env : Env Unit) (α : Type) where
  types : Std.HashMap ValId (TypeExpr env) := {}
  defs : Std.HashMap ValId (Instruction env α) := {}
  codes : Std.HashMap ValId Name := {}

private def Scope.of (fn : Func env α) : Scope env α :=
  fn.blocks.foldl (init := { codes := fn.codes }) fun s b =>
    let s := (b.params ++ b.instrs.map (·.result)).foldl
      (fun s d => { s with types := s.types.insert d.id d.type }) s
    b.instrs.foldl (init := s) fun s i => { s with defs := s.defs.insert i.result.id i }

/-- The fold over a function: its names so far, which a value or label it adds is fresh in; and
the functions of the facts. -/
private abbrev M (env : Env Unit) := StateT NameSupply (FactM env)

/-- The instructions of `rep` at `info`, each value `σ` places where it says and every other a
new value of the function, named after its stem. -/
private def placeStraight {β : Type} (rep : Build.Straight env β) (σ : Std.HashMap ValId ValId)
    (info : α) : M env (Array (Instruction env α) × (ValId → ValId)) := do
  let mut σ := σ
  let mut labels : Std.HashMap Label Label := {}
  for j in rep.instrs do
    -- The blocks of the instruction's logical regions, at any depth: their values and
    -- labels are the function's too.
    let (_, nested) := (j.traverseBlocks (m := StateM (Array (Block env Unit))) fun b => do
      modify (·.push b)
      pure [b]).run #[]
    for d in #[j.result] ++ nested.flatMap fun b => b.params ++ b.instrs.map (·.result) do
      unless σ.contains d.id do
        σ := σ.insert d.id (← NameSupply.freshValue (rep.names[d.id.id]?.getD .base))
    for b in nested do
      labels := labels.insert b.label (← NameSupply.freshLabel (.str .base "every"))
  let place : Fragment.Placement :=
    { val := fun v => σ.getD v v, label := fun l => labels.getD l l, exit := fun _ => none }
  return (rep.instrs.map (Fragment.placeInstruction place fun _ => info), place.val)

/-- `rep`'s instructions placed by `placeStraight`. -/
private def splice {β : Type} (rep : Build.Straight env β) (σ : Std.HashMap ValId ValId)
    (info : α) : M env (Array (Instruction env α)) :=
  (·.1) <$> placeStraight rep σ info

/-- Straight-line code over placeholders for the values `operands`, each with its type: what
`act` emits, given the placeholder of each operand; and where each placeholder goes. -/
private def over {β : Type} (operands : Array (ValId × TypeExpr env))
    (act : (ValId → ValId) → BuildM env Unit β) :
    Except String (Build.Straight env β × Std.HashMap ValId ValId) := do
  let rep ← Build.straight do
    let placed ← operands.mapM fun (v, type) => do
      return (v, (← Build.freshVal (.str .base "held") type).id)
    let places : Std.HashMap ValId ValId := placed.foldl (fun m (v, p) => m.insert v p) {}
    return (placed, ← act fun v => places.getD v v)
  return ({ rep with value := rep.value.2 },
    rep.value.1.foldl (fun σ (v, p) => σ.insert p v) {})

/-- Whether a value of the type `t` holds no reference at all: a primitive of the base. -/
private def holdsNoReference (t : TypeExpr.Raw) : Bool :=
  #[Base.Int.name, Base.Bool.name, Base.String.name, Base.Unit.name].any (t.beq <| .app · #[])

/-- The formula that a value of the type `type` is the object of `o` at a reference, given
the reference and the value: the value is the reference, or is built from it by the one
constructor of a policy's datatype that holds such a reference.  `some none` where no value of
the type holds one, and none where a value may hold one otherwise, so that Thread cannot say
which object it is: an equation that is to except it is not stated. -/
private def objectTest (o : Core.Policy.Object) (type : TypeExpr.Raw) :
    Except String (Option (Option (ValId → ValId → BuildM env Unit ValId))) := do
  let policy := Core.Target.policy env
  let stem (s : String) : Name := .str .base s
  let ref := o.refType policy
  let same ← Build.emitter env Core.Vocab.same.name #[type]
  -- A primitive, or a reference to an object of another type, holds no such reference.
  let holdsNone (t : TypeExpr.Raw) : Bool :=
    holdsNoReference t ||
      policy.objects.any fun o' => o'.name != o.name && t.beq (o'.refType policy)
  if type.beq ref then return some (some fun r w => same (stem "named") #[r, w])
  let datatype := policy.primitives.findSome? fun
    | (_, .datatype dt) => if type.beq (.app (policy.targetName dt.name) #[]) then some dt else none
    | _ => none
  let some dt := datatype | return if holdsNone type then some none else none
  match dt.ctors.filter (·.fields.any (!holdsNone ·.type)) with
  | #[] => return some none
  | #[c] =>
    let #[x] := c.fields | return none
    unless x.type.beq ref do return none
    let holder ← Build.emitter env (policy.targetName c.name) #[]
    return some (some fun r w => do same (stem "named") #[← holder (stem "object") #[r], w])
  | _ => return none

/-- A formula about a field's map, given the counter it speaks of, the map before, the map after
and where each value it names is. -/
private abbrev FieldKept (env : Env Unit) :=
  ValId → ValId → ValId → (ValId → ValId) → BuildM env Unit ValId

/-- The formula that every object of the type `o` allocated under a counter has the field
`f` in one map as in another, unless it is the object of one of `excepted`, each a value
with its type: given the counter, the map before, the map after and where each value is.
One quantified statement about the field's map, whatever holds the object; an excepted value
that cannot be such an object is left out, and none if one may be such an object in a way
Thread cannot state (`objectTest`).  It has no trigger: the field's lookups in the two maps
are the alternative triggers it wants (`core.forallIntTriggers`), but Core's printer writes a
quantifier's trigger groups as one, and as one group of two patterns, both needed, they lose
proofs of a loop's maintenance. -/
private def keptEverywhere (o : Core.Policy.Object) (f : Core.Policy.Field)
    (excepted : Array (ValId × TypeExpr.Raw)) :
    Except String (Option (ValId → ValId → ValId → (ValId → ValId) → BuildM env Unit ValId)) := do
  let policy := Core.Target.policy env
  let stem (s : String) : Name := .str .base s
  let ref := o.refType policy
  let le ← Build.emitter env Core.Vocab.le.name #[]
  let lt ← Build.emitter env Core.Vocab.lt.name #[]
  let and ← Build.emitter env Core.Vocab.boolAnd.name #[]
  let or ← Build.emitter env Core.Vocab.boolOr.name #[]
  let not ← Build.emitter env Core.Vocab.boolNot.name #[]
  let ctor ← Build.emitter env (o.refCtor policy) #[]
  let select ← Build.emitter env Core.Vocab.mapSelect.name #[ref, f.type]
  let sameField ← Build.emitter env Core.Vocab.same.name #[f.type]
  let tests ← excepted.mapM fun (w, type) => do
    return (·.map (w, ·)) <$> (← objectTest (env := env) o type)
  let some tests := tests.mapM id | return none
  let excepted := tests.filterMap id
  return some fun next was now at_ => do
    let every ← Core.Vocab.forallInt fun (a : Val env Base.Int) done => do
      let zero ← Build.emitConst (stem "zero") (.int 0)
      let allocated ← and (stem "allocated")
        #[← le (stem "from") #[zero, a.id], ← lt (stem "under") #[a.id, next]]
      let r ← ctor (stem "ref") #[a.id]
      let same ← sameField (stem "same")
        #[← select (stem "now") #[now, r], ← select (stem "was") #[was, r]]
      let mut holds ← or (stem "kept") #[← not (stem "later") #[allocated], same]
      for (w, isObject) in excepted do
        holds ← or (stem "excepted") #[← isObject r (at_ w), holds]
      Base.jump (done.bind (Val.ofId Base.Bool holds))
    return every.id

/-- A state variable as a frame keeps it: the stem of its name, its type, its read, and `holds`,
the formula that it is kept. -/
private structure Kept (env : Env Unit) (φ : Type) where
  stem : Name
  type : TypeExpr env
  read : Name → Array ValId → BuildM env Unit ValId
  holds : φ

/-- The map of the field `f` of `o` as a frame keeps it: every object allocated under a counter
keeps the field but the objects of `excepted` (`keptEverywhere`); none if Thread cannot state
that. -/
private def keptField (o : Core.Policy.Object) (f : Core.Policy.Field)
    (excepted : Array (ValId × TypeExpr.Raw)) :
    Except String (Option (Kept env (FieldKept env))) := do
  let policy := Core.Target.policy env
  let x := o.fieldVar policy f
  (← keptEverywhere (env := env) o f excepted).mapM fun holds => do
    return { stem := .str .base x.name, type := ← typeOf env x.type
             read := ← Build.emitter env (policy.varGetName x) #[], holds }

/-- The map of each field `keeps` keeps, as a frame keeps it (`keptField`); a field for which
Thread cannot state that is left out.  A policy without objects has no field. -/
private def keptFields (excepted : Array (ValId × TypeExpr.Raw)) (keeps : Keeps) :
    Except String (Array (Kept env (FieldKept env))) :=
  let policy := Core.Target.policy env
  (policy.objects.flatMap fun o => (o.fields.filter (keeps.field o)).map (o, ·)).filterMapM
    fun (o, f) => keptField (env := env) o f excepted

/-- A formula about a global, given its value after and its value before. -/
private abbrev GlobalKept (env : Env Unit) := ValId → ValId → BuildM env Unit ValId

/-- The global `g` as a frame keeps it: its value the same. -/
private def keptGlobal (g : Core.Policy.Global) : Except String (Kept env (GlobalKept env)) := do
  let same ← Build.emitter env Core.Vocab.same.name #[g.type]
  return { stem := .str .base g.name, type := ← typeOf env g.type
           read := ← Build.emitter env ((Core.Target.policy env).varGetName g) #[]
           holds := fun now was => same (.str .base "kept") #[now, was] }

/-- Each global that is not frozen, as a frame keeps it (`keptGlobal`). -/
private def keptGlobals : Except String (Array (Kept env (GlobalKept env))) :=
  ((Core.Target.policy env).globals.filter (!·.frozen)).mapM (keptGlobal (env := env))

/-- What replaces `core.havocState`: the counter chosen and assumed not below what it was, and
each other state variable but a frozen global chosen, the map of a frozen field too, since the
operation may make an object of the type; each frozen field then assumed kept at every object
allocated before (`keptField`), both premises of a havoc (`Premise.havoc`); with the value that
stands for the instruction's result. -/
private def havocState : Except String (Build.Straight env ValId) := do
  let policy := Core.Target.policy env
  let stem (s : String) : Name := .str .base s
  let frozenGlobal (name : String) : Bool := policy.globals.any (fun g => g.frozen && g.name == name)
  let changed := (policy.fieldVars ++ policy.globals).filter (!frozenGlobal ·.name)
  let chosen ← changed.mapM fun g => do
    return (stem g.name, ← typeOf env g.type, ← Build.emitter env (policy.varSetName g) #[])
  let frozen ← keptFields (env := env) #[] { frozen := true, unfrozen := false, globals := false }
  let havoc ← assumes env Premise.havoc
  let next := stem Core.Policy.counterVar.name
  let counter ← (← counterOps (env := env) Premise.havoc).mapM fun ops => do
    return (ops, ← Build.emitter env (policy.varSetName Core.Policy.counterVar) #[],
      ← Build.emitter env Core.Vocab.chooseInt.name #[])
  Build.straight do
    let frozenWere ← frozen.mapM fun k => k.read k.stem #[]
    let (written, before) ← match counter with
      | some ((getNext, atLeast), setNext, chooseNext) =>
        let before ← getNext next #[]
        let after ← chooseNext next #[]
        let written ← setNext (stem "u") #[after]
        discard <| atLeast "grown" before after
        pure (written, some before)
      | none => pure (← Build.emitConst (stem "u") .unit, none)
    for (x, type, set) in chosen do
      discard <| set (stem "u") #[(← choice x type).id]
    if let some before := before then
      for (k, was) in frozen.zip frozenWere do
        discard <| havoc k.stem (← k.holds before was (← k.read k.stem #[]) id)
    return written

/-- What goes before and after the call `d = callee(args…)` (the section above), with `frame`
what Thread states the call leaves alone (`callFrame`): the instructions, and how many of them
go before the call. -/
private def aroundCall (scope : Scope env α) (callee : Func env α) (frame : Option CallFrame)
    (args : Array ValId) (d : ValDecl env) (info : α) :
    M env (Array (Instruction env α) × Nat) := do
  let stem (s : String) : Name := .str .base s
  let typed (vs : Array ValId) : M env (Array (ValId × TypeExpr env)) := vs.mapM fun v => do
    let some type := scope.types[v]? | throw (.internal "a value the call passes has no type")
    return (v, type)
  let actual (k : Nat) : M env ValId := do
    let some a := args[k]?
      | throw (.internal s!"the frame of {callee.name.escaped} names a parameter the call does \
          not pass")
    return a
  let named ← typed (← ((frame.map (·.frame.named)).getD #[]).mapM actual)
  let tests ← ((frame.map (·.frame.tests)).getD #[]).mapM fun (tester, k) => do
    return (← Build.emitter env tester #[], ← actual k)
  -- The frame, once per field it keeps: every object allocated before the call keeps the field,
  -- but the objects the frame names.  A policy without objects has no field, and no counter.
  let equations ← match frame with
    | some f => keptFields (env := env) (named.map fun (v, type) => (v, type.toRaw)) f.keeps
    | none => pure #[]
  -- Each global the frame keeps: an extern's that holds only under tests leaves every one
  -- `inout`, kept where the tests hold; a checked body's procedure takes one `inout` where it
  -- writes it.
  let globals ← if frame.any (·.keeps.globals) then keptGlobals (env := env) else pure #[]
  -- What every extern keeps, whatever its frame: each frozen field of each object allocated
  -- before the call, a premise of its specification (`Premise.frozen`).
  let frozen ← if callee.extern then
      keptFields (env := env) #[] { frozen := true, unfrozen := false, globals := false }
    else pure #[]
  let invariant ← if callee.extern then
      (← allocatedFunction (env := env) d.type.toRaw).mapM fun g =>
        callOf env g #[d.type.toRaw, Core.Policy.counterVar.type]
    else pure none
  let next := stem Core.Policy.counterVar.name
  let counter ← counterOps (env := env) (if callee.extern then Premise.reply else Premise.call)
  let reply ← assumes env Premise.reply
  let frozenAssumed ← assumes env Premise.frozen
  let frameAssumed ← assumes env ((frame.map CallFrame.premise).getD Premise.frame)
  let and ← Build.emitter env Core.Vocab.boolAnd.name #[]
  let implies ← Build.emitter env Core.Vocab.boolImplies.name #[]
  let operands := named ++ (← typed (tests.map (·.2))) ++ #[(d.id, d.type)]
  let (rep, σ) ← over (mergeBy (·.1) #[] operands) fun held => do
    let before ← counter.mapM fun (getNext, _) => getNext next #[]
    let maps ← equations.mapM fun k => k.read k.stem #[]
    let globalsWere ← globals.mapM fun k => k.read k.stem #[]
    let frozenWere ← frozen.mapM fun k => k.read k.stem #[]
    let count := (← get).body.instrs.size
    let after ← counter.mapM fun (getNext, _) => getNext next #[]
    -- Where the frame is defined: its tests, of the values the call passes.
    let defined ← tests.foldlM (init := none) fun acc (test, a) => do
      let t ← test (stem "defined") #[held a]
      match acc with
      | some acc => some <$> and (stem "defined") #[acc, t]
      | none => pure (some t)
    let state (x : Name) (holds : ValId) : BuildM env Unit Unit := do
      let stated ← match defined with
        | some c => implies (stem "framed") #[c, holds]
        | none => pure holds
      discard <| frameAssumed x stated
    if let (some (_, atLeast), some before, some after) := (counter, before, after) then
      discard <| atLeast "grown" before after
      for (k, was) in equations.zip maps do
        state k.stem (← k.holds before was (← k.read k.stem #[]) held)
      for (k, was) in frozen.zip frozenWere do
        discard <| frozenAssumed k.stem (← k.holds before was (← k.read k.stem #[]) held)
      if let some allocated := invariant then
        discard <| reply (stem "allocated") (← allocated (stem "allocated") #[held d.id, after])
    for (k, was) in globals.zip globalsWere do
      state k.stem (← k.holds (← k.read k.stem #[]) was)
    return count
  return (← splice rep σ info, rep.value)

/-! ## What code may write

Which fields a loop keeps, and of which objects, is a summary of its instructions **by
field** (`Effect`): whether they make objects of the field's type, which changes the field's
map only at addresses not yet handed out; the existing objects whose field they may write,
each named by a value they do not make; and whether they may write the field of an object
they cannot name.  Calls are followed.  An extern function writes what its frame names, the
values passed at those positions, and may make objects, of every type, so it changes a frozen
field's map only at addresses not yet handed out; one without a frame Thread reads, or with one
that holds only under tests, may write every field that is not frozen.  A function
with a body may write, of any object, each
field the summary of its body says it may change (`summaries`, once per module), but that a
field its calls keep (`callFrame`) it changes only at the objects it makes: one whose empty
frame Thread checks keeps every field, and may make objects of every type, its summary not
read off its body; another may keep the frozen fields (above).  A call
Thread cannot resolve and one of a function on
a cycle of calls may write any field of any object; `core.havocState` any, but a frozen one
only at addresses not yet handed out, since nothing changes it at an object that exists
(`Core.Policy.Object.frozen`).  And **by
global**, of each global that is not frozen: whether the code may write it only by calls that
keep its value, those of a function whose empty frame Thread checks, or may change it, by a
write of its own, the havoc of the state, or a call of an extern whose frame does not keep it,
of a body that writes it and has no empty frame, or that Thread cannot resolve.  A value names
an object only through the references of the policy's datatypes, their constructors and
their selectors (`Code.origin`); a constant, or a value of a constructor that holds no
reference, names none; any other instruction makes a value whose object the summary cannot
trace. -/

/-- What some code may do to the map of one field: make objects of its type, write the field
of the objects that `objects` name, or write it of an object it cannot name. -/
private structure Effect (β : Type) where
  makes : Bool := false
  objects : Array β := #[]
  unknown : Bool := false

/-- Both effects: the code of one and then of the other. -/
private instance {β : Type} [BEq β] : Append (Effect β) where
  append a b :=
    { makes := a.makes || b.makes, unknown := a.unknown || b.unknown
      objects := mergeBy id a.objects b.objects }

/-- Whether the map of the field may change at all. -/
private def Effect.changes {β : Type} (e : Effect β) : Bool :=
  e.makes || e.unknown || !e.objects.isEmpty

/-- What some code may do to a global that is not frozen, which it writes: write it only by
calls that keep its value, or change it. -/
private inductive GlobalEffect where
  | kept
  | changes
deriving BEq

/-- The effect on each field, by the names of its object type and of the field; and on each
global the code writes, by its name. -/
private structure Effects (β : Type) where
  fields : Std.HashMap (String × String) (Effect β) := {}
  globals : Std.HashMap String GlobalEffect := {}

/-- The effect on the field `f` of `o`: none if `es` has none. -/
private def Effects.on {β : Type} (es : Effects β) (o : Core.Policy.Object)
    (f : Core.Policy.Field) : Effect β :=
  es.fields.getD (o.name, f.name) {}

/-- `es` with `e` added to the effect on the field `f` of `o`. -/
private def Effects.add {β : Type} [BEq β] (es : Effects β) (o : Core.Policy.Object)
    (f : Core.Policy.Field) (e : Effect β) : Effects β :=
  { es with fields := es.fields.insert (o.name, f.name) (es.on o f ++ e) }

/-- `es` with `e` added to the effect on the global `g`: a change stays one. -/
private def Effects.addGlobal {β : Type} (es : Effects β) (g : String) (e : GlobalEffect) :
    Effects β :=
  let e := if es.globals[g]? == some .changes then .changes else e
  { es with globals := es.globals.insert g e }

/-- Where the object of a value comes from, as a summary of some code sees it: a value the
code does not make, which names an object that existed before it; an object the code makes;
no object, a constant or a value of a constructor that holds no reference; or none of
these. -/
private inductive Origin (β : Type) where
  | named (b : β)
  | made
  | none
  | unknown

/-- Some code a summary is of: its blocks, the instruction that makes each value of the
function they are in and the function each of its code constants names, and the name of
each value the code does not make, none for one it makes. -/
private structure Code (env : Env Unit) (α β : Type) where
  blocks : Array (Block env α)
  defs : Std.HashMap ValId (Instruction env α)
  codes : Std.HashMap ValId Name
  outside : ValId → Option β

/-- The constructors of the policy's datatypes that hold one reference to an object and their
selectors of it, what a value names an object through; and the constructors that hold no
reference at all. -/
private def referenceOps : Array Name × Array Name :=
  let policy := Core.Target.policy env
  let ctors := policy.primitives.flatMap fun
    | (_, .datatype dt) => dt.ctors
    | _ => #[]
  (ctors.flatMap fun c => match c.fields with
    | #[x] =>
      if policy.objects.any (x.type.beq <| ·.refType policy) then
        #[policy.targetName c.name, policy.selectorName c.name x.name]
      else #[]
    | _ => #[],
   (ctors.filter (·.fields.all (holdsNoReference ·.type))).map (policy.targetName ·.name))

/-- Where the object of `v` comes from in `c`, following at most `fuel` instructions, with
`through` the operations that name the object of their one operand and `inert` the
constructors that name none. -/
private def Code.origin {β : Type} (c : Code env α β)
    (through inert : Array Name) : Nat → ValId → Origin β
  | fuel, v =>
    let policy := Core.Target.policy env
    match c.outside v with
    | some b => .named b
    | none =>
      match fuel, c.defs[v]? with
      | _, some (.const ..) => .none
      | fuel + 1, some (.apply _ _ r _ args _ _) =>
        if (policy.heapOp? r.name).any (·.2 matches .new) then .made
        else if inert.contains r.name then .none
        else if through.contains r.name then
          match args with
          | #[x] => c.origin through inert fuel x
          | _ => .unknown
        else .unknown
      | _, _ => .unknown

/-- What a call of a function may write, as the effect summary reads it: an extern function's
frame, if Thread reads it as holding at every call; or the fields and the globals a function
with a body may change, and what its calls keep (`callFrame`). -/
private inductive Callee where
  | extern (frame : Option Frame)
  | body (changes : Std.HashSet (String × String)) (globals : Std.HashSet String)
      (keeps : Option Keeps)

/-- The effects of `c` on every field and global, with `callees` what each function it calls may
write: none for a call Thread cannot resolve or of a function on a cycle of calls. -/
private def Code.effects {β : Type} [BEq β]
    (callees : Std.HashMap Name Callee) (c : Code env α β) : Effects β := Id.run do
  let policy := Core.Target.policy env
  let (through, inert) := referenceOps (env := env)
  let origin := c.origin through inert c.defs.size
  -- The effect of writing the field of the object of `v`.
  let write (v : ValId) : Effect β := match origin v with
    | .named b => { objects := #[b] }
    | .made | .none => {}
    | .unknown => { unknown := true }
  let anywhere : Effect β := { makes := true, unknown := true }
  let fields := policy.objects.flatMap fun o => o.fields.map (o, ·)
  let every (e : Core.Policy.Object → Core.Policy.Field → Effect β) (es : Effects β) :=
    fields.foldl (fun es (o, f) => es.add o f (e o f)) es
  -- An extern or the havoc of the state may make objects of each type, which changes a frozen
  -- field's map only at addresses not yet handed out.
  let makesFrozen (e : Effect β) (o : Core.Policy.Object) (f : Core.Policy.Field) : Effect β :=
    if o.frozen.contains f.name then { makes := true } else e
  let globals := policy.globals.filter (!·.frozen)
  let changesGlobals (es : Effects β) := globals.foldl (·.addGlobal ·.name .changes) es
  -- The global that each write of one writes, by the operation.
  let setters : Std.HashMap Name String :=
    globals.foldl (fun m g => m.insert (policy.varSetName g) g.name) {}
  let mut es : Effects β := {}
  for b in c.blocks do
    for i in b.instrs do
      let .apply _ _ r _ args _ _ := i | continue
      if r.name == Core.Vocab.havocState.name then
        es := changesGlobals (every (makesFrozen anywhere) es)
      else if let some target := i.callTarget? c.codes then
        -- The effect of writing the field of the object of the value passed at `k`.
        let passed (k : Nat) : Effect β :=
          ((args[k + 1]?).map write).getD { unknown := true }
        match (target.callee? >>= (callees[·]?) : Option Callee) with
        | some (.extern (some frame)) =>
          es := every (makesFrozen (frame.named.foldl (· ++ passed ·) { makes := true })) es
        | some (.extern none) => es := changesGlobals (every (makesFrozen anywhere) es)
        | some (.body changes written keeps) =>
          es := every (fun o f => if !changes.contains (o.name, f.name) then {}
            else if keeps.any (·.field o f) then { makes := true } else anywhere) es
          let effect := if keeps.any (·.globals) then .kept else .changes
          es := written.fold (·.addGlobal · effect) es
        | none => es := changesGlobals (every (fun _ _ => anywhere) es)
      else if let some g := setters[r.name]? then es := es.addGlobal g .changes
      else match policy.heapOp? r.name, args[0]? with
        | some (o, .new), _ => es := o.fields.foldl (fun es f => es.add o f { makes := true }) es
        | some (o, .set f), some ref => es := es.add o f (write ref)
        | _, _ => pure ()
  return es

/-- What a call of each function of `m` may write (`Callee`), with `frames` what each call keeps
(`callFrame`): for an extern function its frame when it holds at every call (a frame under tests
may state nothing at a call); for a function with a body the fields and globals the effects of
its body change, but for one whose empty frame Thread checks every field and global, which it
keeps.  Each round summarises the functions
whose callees with a body all have a summary, so a function left after as many rounds as
there are functions is on a cycle of calls, and has none of its body: it may change every field
and global, but what each call of it keeps (`frames`), which its exits check. -/
private def summaries (frames : Std.HashMap Name CallFrame) (m : Module.Raw env α)
    (scopes : Std.HashMap Name (Scope env α)) : Std.HashMap Name Callee := Id.run do
  let policy := Core.Target.policy env
  let bodied : Std.HashSet Name :=
    m.funcs.foldl (fun s fn => if fn.extern then s else s.insert fn.name) {}
  let fields := policy.objects.flatMap fun o => o.fields.map (o, ·)
  let keeps (fn : Func env α) : Option Keeps := (frames[fn.name]?).map (·.keeps)
  -- A body that may change every field and every global but what its calls keep.
  let everything (fn : Func env α) : Callee :=
    .body (.ofArray (fields.map fun (o, f) => (o.name, f.name)))
      (.ofArray ((policy.globals.filter (!·.frozen)).map (·.name))) (keeps fn)
  let mut done : Std.HashMap Name Callee := m.funcs.foldl (init := {}) fun acc fn =>
    if fn.extern then acc.insert fn.name (.extern ((framed fn).filter (·.tests.isEmpty)))
    -- A body whose empty frame Thread checks may make objects of every type and write every
    -- global, and keeps it all at what exists: no summary of its body is needed, even on a cycle.
    else if checksFrame fn then acc.insert fn.name (everything fn)
    else acc
  let callees : Array (Func env α × List Name) :=
    (m.funcs.filter (!·.extern)).map fun fn => (fn, fn.callees)
  -- Each round summarises what it can; one that summarises nothing is the fixpoint.
  for _ in m.funcs do
    let before := done.size
    for (fn, gs) in callees do
      if done.contains fn.name then continue
      unless gs.all fun g => !bodied.contains g || done.contains g do continue
      let scope := scopes.getD fn.name {}
      let effects := Code.effects done
        { blocks := fn.blocks, defs := scope.defs, codes := scope.codes
          outside := fun v => fn.params.findIdx? (·.id == v) }
      let changes := fields.foldl (init := {}) fun s (o, f) =>
        if (effects.on o f).changes then s.insert (o.name, f.name) else s
      let written := effects.globals.fold (fun s g _ => s.insert g) {}
      done := done.insert fn.name (.body changes written (keeps fn))
    if done.size == before then break
  -- A body on a cycle of calls: what a call of it keeps, if anything, which its exits check.
  for fn in m.funcs do
    if !fn.extern && !done.contains fn.name && (keeps fn).isSome then
      done := done.insert fn.name (everything fn)
  return done

/-- The blocks of `fn`, threaded as `blocks`, with the heap invariant of each loop with one
entry (`loops`): the block that enters the loop ends by reading the counter and the map of each
field as they are then; and the counter is not below that, and every object allocated on
entry keeps each field it had then, unless it is one of the objects the loop writes that field of
(its effect, `Code.effects`; a field the loop may write of an object it cannot name has no
invariant, nor has one whose map the loop cannot change, or one an object it writes is not
stated of, and a loop with no such field has none at all); and each global that is not frozen,
which the loop writes only by calls that keep its value, keeps it: Core's cut forgets a variable
a call in the loop takes `inout`, whether or not the call keeps it.  A policy without objects has
no counter and no field, so its loops keep only their globals.

Each condition is a loop invariant of the lowering's (`base.loopInvariant`, its annotation
supplied by the lowering, `Core.Supplied`), after the head's own: its region reads the state as
the head is entered and the snapshot where the block entering it ends, as the loop-head pass
makes the facts' (`StrataDyn/Lower/Invariants.lean`). -/
private def loopInvariants (callees : Std.HashMap Name Callee)
    (scope : Scope env (Core.Supplied α)) (fn : Func env (Core.Supplied α))
    (blocks : Array (Block env (Core.Supplied α))) : M env (Array (Block env (Core.Supplied α))) := do
  let policy := Core.Target.policy env
  -- A loop with one entry, the block that ends by reading the state on entry.
  let loops := (loops fn.blocks).filterMap fun loop => match loop.entries with
    | #[entry] => some (loop, entry)
    | _ => none
  if loops.isEmpty then return blocks
  let stem (s : String) : Name := .str .base s
  let next := stem Core.Policy.counterVar.name
  -- A policy without objects has no counter to read and no field to keep: only its globals.
  let counterOps ← if policy.objects.isEmpty then pure none else
    some <$> do
      return (← Build.emitter env (policy.varGetName Core.Policy.counterVar) #[],
        ← Build.emitter env Core.Vocab.le.name #[], ← typeOf env Core.Policy.counterVar.type)
  let mut blocks := blocks
  for (loop, entry) in loops do
    let inside : Std.HashSet ValId := loop.blocks.foldl (init := {}) fun s b =>
      (b.params.map (·.id) ++ b.instrs.map (·.result.id)).foldl (·.insert ·) s
    let effects := Code.effects callees
      { blocks := loop.blocks, defs := scope.defs, codes := scope.codes
        outside := fun v => if inside.contains v then none else some v }
    -- By field: how it is kept, with the objects the loop writes excepted, and the id of its map
    -- on entry.
    let mut fields := #[]
    let mut written : Array (ValId × TypeExpr env) := #[]
    for o in policy.objects do
      for f in o.fields do
        let effect := effects.on o f
        -- Only a field whose map the loop may change, a cut leaving the others as they were,
        -- and that it writes only of objects it names.
        unless effect.changes && !effect.unknown do continue
        let some typed := effect.objects.mapM fun w => (scope.types[w]?).map (w, ·) | continue
        let named := typed.map fun (w, type) => (w, type.toRaw)
        let some kept ← keptField (env := env) o f named | continue
        written := mergeBy (·.1) written typed
        fields := fields.push
          (kept, ← NameSupply.freshValue (stem s!"entry_{(o.fieldVar policy f).name}"))
    -- By global the loop writes only by calls that keep it: how it is kept, and the id of its
    -- value on entry.
    let mut globals := #[]
    for g in policy.globals do
      unless effects.globals[g.name]? == some .kept do continue
      globals := globals.push (← keptGlobal (env := env) g,
        ← NameSupply.freshValue (stem s!"entry_{g.name}"))
    if fields.isEmpty && globals.isEmpty then continue
    -- The counter on entry, where the policy has one: what the fields are kept relative to.
    let counter? ← counterOps.mapM fun ops => do
      return (ops, ← NameSupply.freshValue (stem "entry_next"))
    -- The state on entry, read where the block that enters the loop ends.
    let (snapshot, _) ← over #[] fun _ => do
      let n ← counter?.mapM fun ((getNext, _, _), _) => getNext next #[]
      let maps ← fields.mapM fun (k, _) => k.read k.stem #[]
      let values ← globals.mapM fun (k, _) => k.read k.stem #[]
      return (n, maps ++ values)
    let entries := fields.map (·.2) ++ globals.map (·.2)
    let counterAt : List (ValId × ValId) := match snapshot.value.1, counter? with
      | some n, some (_, entryNext) => [(n, entryNext)]
      | _, _ => []
    let placed : Std.HashMap ValId ValId :=
      (entries.zip snapshot.value.2).foldl (fun σ (id, was) => σ.insert was id) (.ofList counterAt)
    let operands := written ++ (counter?.map fun ((_, _, type), entryNext) => (entryNext, type)).toArray ++
      fields.map (fun (k, id) => (id, k.type)) ++ globals.map fun (k, id) => (id, k.type)
    -- The invariant's conditions, each the region of a loop invariant of the lowering's, over
    -- the state the head is entered with and the snapshot taken where its entry ends.
    let counterCodes ← counter?.toArray.mapM fun ((getNext, le, _), entryNext) => do
      return (stem "loop_counter", ← over operands fun at_ => do
        le (stem "grown") #[at_ entryNext, ← getNext next #[]])
    -- A field is kept relative to the counter, so only a policy with objects has one to keep.
    let fieldCodes ← match counter? with
      | some (_, entryNext) => fields.mapM fun (k, id) => do
        return ((.str k.stem "loop_kept" : Name), ← over operands fun at_ => do
          k.holds (at_ entryNext) (at_ id) (← k.read k.stem #[]) at_)
      | none => pure #[]
    let globalCodes ← globals.mapM fun (k, id) => do
      return ((.str k.stem "loop_kept" : Name), ← over operands fun at_ => do
        k.holds (← k.read k.stem #[]) (at_ id))
    let codes := counterCodes ++ fieldCodes ++ globalCodes
    let mut next := #[]
    for b in blocks do
      let .apply info .. := b.term
      let mut b := b
      if b.label == entry then
        b := { b with instrs := b.instrs ++ (← splice { snapshot with value := () } placed info) }
      if b.label == loop.head then
        let mut invariants := #[]
        for (name, code, σ) in codes do
          let (instrs, val) ← placeStraight code σ info
          let label ← NameSupply.freshLabel (.str .base "inv")
          let result ← NameSupply.freshValue name
          invariants := invariants.push (.apply { info with supplier := .lowering } ⟨result, Base.Unit⟩
            (Base.loopInvariant.ref (e := env)) ⟨#[], rfl⟩ #[] #[]
            #[⟨#[{ label, params := #[], instrs, term := .ret info (val code.value), info }]⟩])
        b := b.insertAfterInvariants invariants
      next := next.push b
    blocks := next
  return blocks

/-- What an entry function starts with: the counter is not negative, and each reference its
parameters hold is allocated (`Premise.start`). -/
private def atEntry (fn : Func env α) :
    M env (Array (Instruction env α)) := do
  let stem (s : String) : Name := .str .base s
  let next := stem Core.Policy.counterVar.name
  let some (getNext, atLeast) ← counterOps (env := env) Premise.start | return #[]
  let start ← assumes env Premise.start
  let holding ← fn.params.filterMapM fun p => do
    let some g ← allocatedFunction (env := env) p.type.toRaw | return none
    return some (p.id, ← callOf env g #[p.type.toRaw, Core.Policy.counterVar.type])
  let (rep, σ) ← over (fn.params.map fun p => (p.id, p.type)) fun held => do
    let n ← getNext next #[]
    discard <| atLeast "started" (← Build.emitConst (stem "zero") (.int 0)) n
    for (p, allocated) in holding do
      discard <| start (stem "allocated") (← allocated (stem "allocated") #[held p, n])
  splice rep σ fn.info

/-- What `fn`, a function with a body, keeps at every object allocated before it starts (`keeps`,
`exitKeeps`), checked where its body applies `op`, the check the lowering ends each of its exits
with (`Lower.policyFrames`): at its entry, the counter and the map of each field and each global
it keeps as it finds them; in place of each `op`, an assertion of kind `fault` that every object
allocated before the entry keeps each such field (`keptEverywhere`) and each such global its
value, and, where it keeps the frozen fields, each frozen global its value and the counter not
below what it was, the rest of the target's world law; annotated as the check: what its callers
assume, a claim of its empty frame or of the lowering's.  The frozen part rechecks what the
refusals exclude (`frozenWrite`, `frozenFieldWrite`, `heapVarOp`), so that each check is the
check its rule makes.  Each check's result stays defined, as `base.unit`.  The blocks, the
entry's with the snapshot after its invariants; a check of nothing, under a policy without what
`keeps` names, is dropped. -/
private def frameChecks (keeps : Keeps) (op : Name) (fn : Func env α)
    (blocks : Array (Block env α)) : M env (Array (Block env α)) := do
  let stem (s : String) : Name := .str .base s
  -- Only the counter's reader: the check asserts, and assumes nothing of a premise.
  let counter ← counterOps (env := env) Premise.call
  let fault ← Build.emitter env Core.AssertKind.fault.insn #[]
  -- A policy without objects has no field, and no counter.
  let fields ← keptFields (env := env) #[] keeps
  -- The frozen part of what a body keeps is the target's world law: each frozen field of what
  -- exists, each frozen global, and the counter not lower.
  let frozenGlobals ← if keeps.frozen then
      ((Core.Target.policy env).globals.filter (·.frozen)).mapM fun g => keptGlobal (env := env) g
    else pure #[]
  let globals := (← if keeps.globals then keptGlobals (env := env) else pure #[]) ++ frozenGlobals
  let grown := if keeps.frozen then counter else none
  -- A check's result stays defined, as `base.unit`, which the conversion drops where unused.
  let unitOf : Instruction env α → Array (Instruction env α)
    | .apply info d .. => #[.const info d .unit]
    | .const .. => #[]
  if fields.isEmpty && globals.isEmpty && grown.isNone then
    return blocks.map fun b =>
      { b with instrs := b.instrs.flatMap fun i => if i.applies (· == op) then unitOf i else #[i] }
  let le ← Build.emitter env Core.Vocab.le.name #[]
  let (snap, _) ← over #[] fun _ => do
    let before ← counter.mapM fun (getNext, _) => getNext (stem Core.Policy.counterVar.name) #[]
    let fieldsWere ← fields.mapM fun k => k.read k.stem #[]
    let globalsWere ← globals.mapM fun k => k.read k.stem #[]
    return (before, fieldsWere, globalsWere)
  let (entered, place) ← placeStraight snap {} fn.info
  let before := place <$> snap.value.1
  let fieldsWere := snap.value.2.1.map place
  let globalsWere := snap.value.2.2.map place
  let counterType ← typeOf env Core.Policy.counterVar.type
  let operands := (before.map fun b => #[(b, counterType)]).getD #[] ++
    (fields.zip fieldsWere).map (fun (k, w) => (w, k.type)) ++
    (globals.zip globalsWere).map fun (k, w) => (w, k.type)
  let blocks ← blocks.mapM fun b => do
    let instrs ← b.instrs.flatMapM fun i => do
      let .apply info _ r .. := i | return #[i]
      unless r.name == op do return #[i]
      let (rep, σ) ← over operands fun held => do
        if let some next := before then
          for (k, was) in fields.zip fieldsWere do
            let now ← k.read k.stem #[]
            discard <| fault (.str k.stem "frame") #[← k.holds (held next) (held was) now held]
        for (k, was) in globals.zip globalsWere do
          discard <| fault (.str k.stem "frame") #[← k.holds (← k.read k.stem #[]) (held was)]
        if let (some (getNext, _), some next) := (grown, before) then
          let now ← getNext (stem Core.Policy.counterVar.name) #[]
          discard <| fault (.str (stem Core.Policy.counterVar.name) "frame")
            #[← le (stem "grown") #[held next, now]]
      return (← splice rep σ info) ++ unitOf i
    return { b with instrs }
  return blocks.modify 0 (·.insertAfterInvariants entered)

/-- `b` with each heap instruction and `core.havocState` replaced (`replacement`,
`havocState`) and, in the body `scope` is read off, `core.allocated` applied as the function of its operand's type and each call of a
function of `stated` between what Thread states around it (`aroundCall`), with what the call
keeps (`callFrame`). -/
private def threadBlock (stated : Std.HashMap Name (Func env α × Option CallFrame))
    (body : Option (Func env α × Scope env α)) (b : Block env α) : M env (Block env α) := do
  let policy := Core.Target.policy env
  let mut instrs := #[]
  for h : k in [:b.instrs.size] do
    let i := b.instrs[k]
    let .apply info d r typeArgs args _ _ := i | instrs := instrs.push i
    if let some (o, op) := policy.heapOp? r.name then
      let rep ← replacement (env := env) o op
      let σ : Std.HashMap ValId ValId :=
        (rep.value.1.zip args).foldl (fun σ (p, a) => σ.insert p a) {}
      instrs := instrs ++ (← splice rep (σ.insert rep.value.2 d.id) info)
    else if r.name == Core.Vocab.havocState.name then
      let rep ← havocState (env := env)
      instrs := instrs ++ (← splice rep (.ofList [(rep.value, d.id)]) info)
    else if r.name == Core.Vocab.allocated.name then
      let (#[⟨.type, type⟩], #[v]) := (typeArgs.args, args)
        | throw (.internal "core.allocated takes one type and one value")
      -- Dyn's checker admits no call in a contract's region.
      if body.isNone then
        throw .allocatedInContract
      -- The counter is read only where a fact is built: a type that holds no reference, under
      -- a policy with objects or without, has the trivial fact.
      let allocated ← (← allocatedFunction (env := env) type.toRaw).mapM fun g => do
        return (← callOf env g #[type.toRaw, Core.Policy.counterVar.type],
          ← Build.emitter env (policy.varGetName Core.Policy.counterVar) #[])
      let stem (s : String) : Name := .str .base s
      let (rep, σ) ← over #[(v, type)] fun held => do
        match allocated with
        | some (call, getNext) => call (stem "allocated") #[held v, ← getNext (stem "next") #[]]
        | none => Build.emitConst (stem "allocated") (.bool true)
      instrs := instrs ++ (← splice rep (σ.insert rep.value d.id) info)
    else
      let callee := do
        let (fn, scope) ← body
        return (fn, scope, ← stated[← i.callTarget? scope.codes >>= (·.callee?)]?)
      match callee with
      | some (_, scope, callee, frame) =>
        let (stated, count) ←
          aroundCall scope callee frame (args.extract 1) d info
        instrs := instrs ++ stated.extract 0 count ++ #[i] ++ stated.extract count
      | none => instrs := instrs.push i
  return { b with instrs }

/-- `fn`, whose body `scope` is read off, with the heap instructions of its body and of its
contract's regions replaced, what a call of a function of `stated` leaves known stated after
each, the invariant of each loop, with `callees` what a call of each function may write, the
invariant assumed at its entry if `entry`, and what it keeps checked where its exits' checks are
(`checks`, `exitKeeps`, `frameChecks`). -/
private def threadFunc
    (stated : Std.HashMap Name (Func env (Core.Supplied α) × Option CallFrame))
    (callees : Std.HashMap Name Callee) (scope : Scope env (Core.Supplied α)) (entry : Bool)
    (checks : Option (Keeps × Name)) (fn : Func env (Core.Supplied α)) :
    FactM env (Func env (Core.Supplied α)) := do
  let act : M env (Array (Block env (Core.Supplied α)) × Contract env (Core.Supplied α)) := do
    -- A region of the body, a loop invariant's or a logical binder's, is a condition over the
    -- state its instruction finds, threaded as a contract's region is, before the block.  Plain
    -- control leaves no terminator a region (`PlainControlBy`), so instructions' are all there are.
    let regions (b : Block env (Core.Supplied α)) : M env (Block env (Core.Supplied α)) := do
      let instrs ← b.instrs.mapM
        (·.traverseBlocks fun b => do return [← threadBlock stated none b])
      return { b with instrs }
    let blocks ← fn.blocks.mapM fun b => do threadBlock stated (some (fn, scope)) (← regions b)
    let blocks ← if fn.extern then pure blocks else loopInvariants callees scope fn blocks
    let blocks ← if entry && !fn.extern then
        let assumed ← atEntry fn
        pure (blocks.modify 0 (·.insertAfterInvariants assumed))
      else pure blocks
    let blocks ← match checks with
      | some (keeps, op) => frameChecks keeps op fn blocks
      | none => pure blocks
    let contract ← fn.contract.traverseRegions
      (·.traverseBlocks fun b => do return [← threadBlock stated none b])
    -- A checked frame is consumed: its exits and its callers state it.
    let contract := if checksFrame fn then { contract with writes := none } else contract
    return (blocks, contract)
  let ((blocks, contract), supply) ← act.run (NameSupply.of fn)
  return { fn with blocks, contract, names := supply.values.names }

/-- The first write of a frozen field (`Core.Policy.Object.frozen`) in `fn` at an object other
than one its block made before it with no call (`base.callCode`) or havoc of the state between,
with where (`Thread.Reason.frozenWrite`).  Only a body's blocks are read: a write in a
contract's region or a logical binder's, which threading threads, the conversion to Core refuses,
since a contract cannot apply it (`Convert.Reason.notExpression`). -/
private def frozenWrite? (fn : Func env α) : Option (Point × Name) :=
  let policy := Core.Target.policy env
  fn.blocks.toList.findSome? fun b => Id.run do
    -- The objects the block made since its last call or havoc.
    let mut made : Std.HashSet ValId := {}
    for (i, k) in b.instrs.toList.zipIdx do
      let .apply _ d r _ args _ _ := i | continue
      if r.name == (Base.callCode.ref (e := env)).name || r.name == Core.Vocab.havocState.name then
        made := {}
      match policy.heapOp? r.name with
      | some (_, .new) => made := made.insert d.id
      | some (o, .set f) =>
        if o.frozen.contains f.name && !(args[0]?.any made.contains) then
          return some (⟨b.label, k⟩, r.name)
      | _ => pure ()
    return none

/-- Every block of a region of `fn`, at any depth: a logical binder's or a loop invariant's in its
body, and each of its contract's. -/
private def regionBlocks (fn : Func env α) : List (Block env α) :=
  (fn.blocks.toList.flatMap fun b =>
    Instruction.nestedBlocksList b.instrs.toList ++ Terminator.nestedBlocks b.term) ++
  Region.blocksList fn.contract.regions

/-- The first check of what a body keeps (`core.kept`, `core.keptFrozen`) in `fn` other than where
the lowering puts the one its frame asks (`exitKeeps`, `Lower.policyFrames`): last in a block of
its body that leaves it by a jump to its exit; with where.  Any in a region is one. -/
private def misplacedCheck (fn : Func env α) : Option (Point × Name) :=
  let isCheck (n : Name) : Bool := n == Core.Vocab.kept.name || n == Core.Vocab.keptFrozen.name
  let own := (exitKeeps fn).map (·.2)
  (firstIn (regionBlocks fn) isCheck).or <| firstWhere fn.blocks.toList fun b k i =>
    i.applies isCheck &&
      !(i.applies (some · == own) && k + 1 == b.instrs.size && (exitJump? b).isSome)

/-- The first write in `fn`, whose body `scope` is read off, of a frozen field
(`Core.Policy.Object.frozen`) of an object `fn` does not make (`Code.origin`), with where: the
policy's rule that nothing changes a frozen field of an object that exists, which a caller assumes
of a call (`callFrame`).  A write in a region names no object the body makes, nor does one at a
block parameter, whose cell `Code.origin` does not follow. -/
private def frozenFieldWrite (scope : Scope env α) (fn : Func env α) : Option (Point × Name) :=
  let policy := Core.Target.policy env
  let (through, inert) := referenceOps (env := env)
  let code : Code env α Nat :=
    { blocks := fn.blocks, defs := scope.defs, codes := scope.codes
      outside := fun v => fn.params.findIdx? (·.id == v) }
  let origin := code.origin through inert scope.defs.size
  firstWhere fn.allBlocks fun _ _ i => match i with
    | .apply _ _ r _ args _ _ =>
      match policy.heapOp? r.name, args[0]? with
      | some (o, .set f), some ref => o.frozen.contains f.name && !(origin ref matches .made)
      | _, _ => false
    | .const .. => false

/-- The first function of `m` that makes a reference from an address, applying the constructor
of a reference type of the target's policy, with where (`firstApplied`); none if none does. -/
def forged (m : Module.Raw env α) : Option (Located Thread.Reason) :=
  let policy := Core.Target.policy env
  m.funcs.findSome? fun fn =>
    (firstApplied fn fun n => policy.objects.any (·.refCtor policy == n)).map fun (point, op) =>
      { function := fn.name, point := some point, reason := .forgedReference op }

/-- No function of `m` makes a reference from an address (`forged`): no explicit application of a
reference type's constructor, in a body, a contract or a region.  It says nothing of where every
value of a verification comes from: a pure approximation may choose a reference and assume
nothing of it, and what an entry or a call is given stays a premise. -/
@[expose] def Unforged (m : Module.Raw env α) : Prop := (forged m).isNone

instance (m : Module.Raw env α) : Decidable (Unforged m) :=
  inferInstanceAs (Decidable ((forged m).isNone = true))

/-- The shape threading takes: demoted, and every reference a function makes from an address is
a placeholder no run reads (`Core.placeholders`): the module makes none (`Unforged`), or
demotion made it, with the placeholders, from a module that makes none, and then each such
reference is what a cell holds before the first edge into its block writes it.  The second is
how the chain establishes it (`Stage.demote`): forging is decided before demotion adds its
placeholders, which no check of the demoted module could tell from a forged reference. -/
@[expose] def Padded (m : Module.Raw env α) : Prop :=
  DemotedUnder Core.keepsRegions m ∧ (Unforged m ∨ ∃ (m₀ : Module env α)
    (h : DemotableBy (·.PlainUnder Core.keepsRegions) m₀.raw)
    (m' : { m' : Module env α // DemotedUnder Core.keepsRegions m'.raw }),
    Unforged m₀.raw ∧ demoteUnder Core.keepsRegions Core.placeholders m₀ h = .ok m' ∧
      m'.val.raw = m)

/-- Admit a module demoted outside the pipeline to threading (`Padded`) if it makes no
reference from an address. -/
def Stage.unforged (s : Stage env α (DemotedUnder Core.keepsRegions)) :
    Except (Located Thread.Reason) (Stage env α Padded) :=
  match h : forged s.module.raw with
  | some e => .error e
  | none => .ok (s.next s.module ⟨s.shape, .inl (by simp [Unforged, h])⟩)

/-- Whether each value `core.allocated` makes in `fn` is used only as what an assumption assumes
(the table's havoc, `StrataDyn/Core/Table.lean`): its fact is a function that may say less than
the operation, at a type it cannot look into, which is safe to assume and not to assert. -/
private def allocatedOnlyAssumed (fn : Func env α) : Bool :=
  let blocks := fn.allBlocks
  let made : Std.HashSet ValId := blocks.foldl (init := {}) fun s b =>
    b.instrs.foldl (init := s) fun s i =>
      if i.applies (· == Core.Vocab.allocated.name) then s.insert i.result.id else s
  made.isEmpty || blocks.all fun b =>
    -- Each instruction's own operands and edge arguments: a region's are its own block's.
    b.instrs.all (fun i =>
      i.applies (fun n => (Core.Justification.of? n).isSome) ||
        !(RefToReg.instrUses i).any made.contains) &&
      !(b.term.args ++ b.term.succs.flatMap (·.args)).any made.contains

/-- A threaded stage, and the functions of the facts about references threading made, by name:
what the conversion to Core is to make functions with definitions (`Lower.toCore`'s
`definable`). -/
structure Threading (env : Env Unit) [base ≼ env] [Core.Vocab.env ≼ env] [Core.Target env]
    (α : Type) where
  stage : Stage env α Threaded
  facts : Array Name

/-- The stage the conversion to Core takes (`Lower.toCore`). -/
def Threading.boundary (t : Threading env α) : Stage env α (DemotedUnder Core.keepsRegions) :=
  t.stage.weaken fun _ h => h.1

/-- `s` with each heap instruction as reads and writes of the state variables of the threaded
heap, what each call of a function without a body, or of one that may raise the counter,
leaves known stated after it, the heap invariant of each loop, the invariant assumed at the
start of each function of `entries`, and the functions of the facts about references added;
rechecked, in the shape `Threaded`, with the facts' functions; approximate if the module states
`core.havocState` itself or applies `core.allocated`, which threading interprets for verification
only: Dyn's engine runs no `core.allocated`, a contract's operation, which threading computes
from the counter.  `s` makes no
reference from an address but demotion's placeholders (`Padded`), so every reference it holds
that a run reads is one an allocation made, a parameter's, a call's result, or read from where
one of those went, which an entry and a call assume allocated.  A function with a body and a
`writes` frame written empty has it checked where the lowering ends each of its exits with
`core.kept`, written out here, and stated after each call of it, and loses it; one without a frame
that may raise the counter and whose exits end with `core.keptFrozen` has its frame of the frozen
fields checked and stated so too.  Each assumption threading states is a premise of its kind
(`Lower.Premise`).  Refused, a module that keeps not to what threading takes it to: one that
already writes the counter, a frozen global or a field's map, reads a field's map, or writes a
frozen field of an object the function does not make, or at an object other than one its block
made before it with no call between, which would break the premise each call of an extern and
each havoc of the state takes; has a function with a body and a `writes` frame not written empty,
which nothing checks, or one written empty and a call of a function whose frame is not, of a code
pointer it does not name or a return other than by a jump; has a function whose exits check what
it keeps and one that does not, or such a check elsewhere; uses `core.allocated` other than as an
assumption; or, on a target without an allocation counter, applies `core.havocState` in a region,
of which threading would keep nothing.  A clause that reads the state at the call at what that state does
not name, the conversion to Core refuses, whose rule it is (`Convert`, what each value is built
from). -/
def Stage.thread (s : Stage env (Core.Supplied α) Padded) (entries : Name → Bool := fun _ => false) :
    Except (Located Thread.Reason) (Threading env (Core.Supplied α)) := do
  let m := s.module.raw
  let counterless := (Core.Target.policy env).counter?.isNone
  let refuse (function : Name) (reason : Thread.Reason) : Located Thread.Reason :=
    { function, reason }
  unless m.ghosts.isEmpty do throw (refuse m.name .ghosts)
  -- Written empty, extern or not: a region that names no object, `core.noLoc` say, is not.
  let emptyFramed : Std.HashSet Name := m.funcs.foldl (init := {}) fun s h =>
    if h.contract.writes.map (·.isEmpty) == some true then s.insert h.name else s
  let scopes : Std.HashMap Name (Scope env (Core.Supplied α)) :=
    m.funcs.foldl (fun acc fn => acc.insert fn.name (Scope.of fn)) {}
  -- What threading takes the module to keep to, refused where it does not.
  for fn in m.funcs do
    if let some (point, op) := firstApplied fn (isHeapVarOp (env := env)) then
      throw { function := fn.name, point := some point, reason := .heapVarOp op }
    if let some (point, op) := firstApplied fn (writesFrozen (env := env)) then
      throw { function := fn.name, point := some point, reason := .frozenGlobalWrite op }
    if let some (point, op) := frozenFieldWrite (scopes.getD fn.name {}) fn then
      throw { function := fn.name, point := some point, reason := .frozenFieldWrite op }
    if let some (point, op) := frozenWrite? fn then
      throw { function := fn.name, point := some point, reason := .frozenWrite op }
    unless decide fn.FramedExtern || checksFrame fn do throw (refuse fn.name .uncheckedFrame)
    if checksFrame fn then
      for target in calledIn fn do
        match target with
        | .code g => unless emptyFramed.contains g do throw (refuse fn.name (.frameCallee g))
        | .pointer => throw (refuse fn.name .frameIndirect)
      unless exitsByJump fn do throw (refuse fn.name .frameExitArm)
    if let some (point, op) := misplacedCheck fn then
      throw { function := fn.name, point := some point, reason := .misplacedFrameCheck op }
    -- Every exit checks what the body keeps before any caller states it.
    if let some (_, op) := exitKeeps fn then
      unless exitsCheck op fn do throw (refuse fn.name .exitUnchecked)
    unless allocatedOnlyAssumed fn do throw (refuse fn.name .allocatedNotAssumed)
    if counterless then
      if let some (point, _) := firstIn (regionBlocks fn) (· == Core.Vocab.havocState.name) then
        throw { function := fn.name, point := some point, reason := .havocInRegion }
  let raises := raisesCounter m
  let frames : Std.HashMap Name CallFrame := m.funcs.foldl (init := {}) fun acc fn =>
    match callFrame (raises fn.name) fn with
    | some frame => acc.insert fn.name frame
    | none => acc
  -- A function whose frame Thread checks has its frame stated after each call too.
  let stated : Std.HashMap Name (Func env (Core.Supplied α) × Option CallFrame) :=
    m.funcs.foldl (fun acc fn => if raises fn.name || checksFrame fn then
      acc.insert fn.name (fn, frames[fn.name]?) else acc) {}
  let callees := summaries frames m scopes
  let mut facts : Facts env := { taken := m.funcs.foldl (·.insert ·.name) {} }
  let mut funcs := #[]
  for fn in m.funcs do
    -- What a body keeps is checked where its exits' checks are.
    let scope := scopes.getD fn.name {}
    match (threadFunc stated callees scope (entries fn.name) (exitKeeps fn) fn).run facts with
    | .ok (fn', facts') =>
      funcs := funcs.push fn'
      facts := facts'
    | .error reason => throw (refuse fn.name reason)
  match Module.Raw.check { m with funcs := funcs ++ facts.funcs.map (·.map fun _ => m.info) } with
  | .error names => throw (refuse m.name (.illFormed names))
  | .ok m' =>
    if h : Threaded m'.raw then
      let interpreted := m.funcs.any (·.applies fun n =>
        n == Core.Vocab.havocState.name || n == Core.Vocab.allocated.name)
      return { stage := s.next m' h (approximating := interpreted)
               facts := facts.funcs.map (·.name) }
    else throw (refuse m.name .notThreaded)

end Lower

end

end Strata.Dyn
