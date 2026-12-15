/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import all StrataDynTest.Lower.ThreadTest
meta import StrataDynTest.Lower.ToyCore
meta import StrataDyn.Lower.Verify
meta import StrataDyn.Env.WF

/-! # A frozen field across two calls

`main` writes its own cell and calls `mk`, which calls `g` to allocate another. The verifier
must establish that both callees preserve the old field, whether `g` returns by a jump or by
either arm of a branch. Check the obligations as well as their results: dropping the frame
checks altogether would also leave no failure. -/

namespace Strata.Dyn.ThreadTest

#eval show IO Unit from IO.FS.withTempDir fun dir => do
  for arms in [true, false] do
    let m ← IO.ofExcept ((← Module.read CoreFrozenCell.env (unframed arms true) "toy.dyn").mapError toString)
    let t ← IO.ofExcept (threadOf m)
    let c ← IO.ofExcept (ToyCore.premised (t.toCore (onlyUsedTypes := true)))
    let path := dir / "calls.core.st"
    IO.FS.writeFile path (toString c.program)
    let r ← IO.ofExcept ((← Lower.Verify.verify path.toString { entries := #[] }).mapError Prod.snd)
    let results ← IO.ofExcept r.results
    let exits := [("mk", 0), ("g", 0)] ++ (if arms then [("g", 1)] else [])
    let expected := exits.flatMap fun (f, k) => ["Cell_value", "next"].map fun field =>
      s!".toy.{f}!fault.{field}.frame#{k}"
    unless (results.toList.map (·.obligation.label)).mergeSort == expected.mergeSort &&
        results.all (fun vc => Lower.Sites.Status.of vc == .pass) do
      throw (.userError s!"arms {arms}: {r.lines}")

end Strata.Dyn.ThreadTest
