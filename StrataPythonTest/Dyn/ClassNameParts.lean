/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public meta import StrataPython.Dyn.PyCoreEnv
public meta import StrataDyn.WF
public meta import StrataDyn.Attr

/-! # Class names' parts against `String.splitOn`

`ClassName.parse` takes the parts of a name between its dots from `dotParts`, which splits the
characters so that the kernel reduces it.  These are what the tests compare with the parts
`String.splitOn "."` gives: `dynGoldenRead` on every golden it reads back
(`StrataPythonTest/Dyn/GoldenRead.lean`), compiled, and
`StrataPythonTestExtra/PyCoreEnvClassNameTest.lean` on the tests' other `.dyn` files. -/

namespace StrataPython.Dyn.ClassNameParts

open Strata.Dyn
open StrataPython.Dyn.PyCoreEnv

/-- Whether `dotParts` gives `s` the parts `String.splitOn "."` does. -/
public meta def agrees (s : String) : Bool := dotParts s == s.splitOn "."

/-- The strings of an attribute's value, in its lists and records too. -/
public meta def attrStrings : AttrValue → List String
  | .const (.str s) => [s]
  | .const _ => []
  | .list vs => (vs.attach.map fun ⟨v, _⟩ => attrStrings v).toList.flatten
  | .record fs =>
    (fs.attach.map fun ⟨(_, v), h⟩ =>
      have : sizeOf v < 1 + sizeOf fs := by
        have hlt := Array.sizeOf_lt_of_mem h
        simp only [Prod.mk.sizeOf_spec] at hlt
        omega
      attrStrings v).toList.flatten

/-- The string constants of `m`, as the reader decoded them: those of the instructions of its
functions' bodies and contracts and of its ghosts, and those of its functions' attributes, the
only ones the printer writes (`StrataDyn/Attr.lean` in the StrataDyn package). -/
public meta def constants {env : Env Unit} [base ≼ env] {α : Type} [HasAttrs α]
    (m : Module.Raw env α) : List String :=
  let blocks := m.ghosts.toList.flatMap (Region.blocksList ·.regions) ++
    m.funcs.toList.flatMap fun f =>
      Region.blocksList f.contract.regions ++ Block.withNestedList f.blocks.toList
  (blocks.flatMap fun b => b.instrs.toList.filterMap fun
    | .const _ _ (.str s) => some s
    | _ => none) ++
  m.funcs.toList.flatMap fun f => (HasAttrs.attrs f.info).toList.flatMap (attrStrings ·.2)

/-- A string constant of `m` whose parts `dotParts` and `String.splitOn "."` disagree on. -/
public meta def disagreement? {env : Env Unit} [base ≼ env] {α : Type} [HasAttrs α]
    (m : Module.Raw env α) : Option String :=
  (constants m).find? (!agrees ·)

end StrataPython.Dyn.ClassNameParts
