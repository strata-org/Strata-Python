/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataDyn.Exec.Recheck

/-! # Every built table, checked again with every module's private declarations in view

`recheckTableModules` checks each built module of this package that holds a table in its own
process, which imports the module alone, where every module, with its private declarations and
compiled code, is visible, and checks its tables again.  This package's tables must have no
findings.  It also prints the first loop that each library loop in `endingPartials` reaches, so
that a change of Lean's library shows here.  The StrataDyn package checks its own tables, and the
deliberate findings of its tests, in its `StrataDynTestExtra/DynRecheckTest.lean`.  This file
imports only the core, and runs after the build. -/

namespace Strata.Dyn.RecheckTest

/-- The findings the recheck must report, sorted. -/
private meta def expected : Array String := #[
  "the trusted library loop String.Slice.foldl reaches WellFounded.extrinsicFix₃ (String.Slice.foldl → Std.Iterators.Types.Map.instIteratorLoop → Std.IteratorLoop.defaultImplementation → Std.IterM.DefaultConsumers.forIn' → WellFounded.extrinsicFix₃)",
  "the trusted library loop String.Slice.isNat reaches WellFounded.extrinsicFix₃ (String.Slice.isNat → String.Slice.RevByteIterator.instForInCharOfMonad → Std.Iterators.Types.Map.instIteratorLoop → Std.IteratorLoop.defaultImplementation → Std.IterM.DefaultConsumers.forIn' → WellFounded.extrinsicFix₃)",
  "the trusted library loop String.Slice.toInt? reaches WellFounded.extrinsicFix₃ (String.Slice.toInt? → String.Slice.toNat? → String.Slice.foldl → Std.Iterators.Types.Map.instIteratorLoop → Std.IteratorLoop.defaultImplementation → Std.IterM.DefaultConsumers.forIn' → WellFounded.extrinsicFix₃)",
  "the trusted library loop String.Slice.toNat? reaches WellFounded.extrinsicFix₃ (String.Slice.toNat? → String.Slice.foldl → Std.Iterators.Types.Map.instIteratorLoop → Std.IteratorLoop.defaultImplementation → Std.IterM.DefaultConsumers.forIn' → WellFounded.extrinsicFix₃)"]

#eval show IO Unit from do
  let found ← Strata.Dyn.Exec.recheckTableModules ".lake/build/lib/lean" "." ".lake/build/bin/dynRecheck"
  IO.println s!"DynRecheckTest: {found.size} findings"
  unless found == expected do
    for f in found do IO.println f
    throw <| IO.userError "DynRecheckTest: the findings differ from the expected ones"

-- A run of the executable that fails is the recheck's failure, not a pass.
#eval show IO Unit from do
  let r ← (Strata.Dyn.Exec.recheckTableModules ".lake/build/lib/lean" "." "false").toBaseIO
  match r with
  | .ok _ => throw <| IO.userError "DynRecheckTest: a failed run of the recheck passed"
  | .error e =>
    -- `false` exits with 1 on the first module the recheck runs.
    let msg := toString e
    unless msg.startsWith "dynRecheck " && (msg.splitOn " failed (1):").length == 2 do
      throw <| IO.userError s!"DynRecheckTest: a failed run gave another error: {e}"

end Strata.Dyn.RecheckTest
