/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataPythonTest.Dyn.ClassNameParts
meta import StrataPythonTest.Dyn.GoldenRead
meta import StrataDyn.DDMRead
meta import StrataDyn.Env.WF

/-! # Class names split as `String.splitOn` splits them

`ClassName.parse` takes the parts of a name between its dots from `dotParts`, which splits the
characters, so that the kernel reduces it.  This test, not a proof, checks that they are the
parts `String.splitOn "."` gives (`StrataPythonTest/Dyn/ClassNameParts.lean`) on: a few names,
such as a tab, a NUL, a backslash and the class names the rules test builds; every string of at
most five of the characters `.`, `a`, a tab, a newline, `é` and `𝒳`; and every string constant
the reader gives for every `.dyn` file under `StrataPythonTest/` and `StrataPythonTestExtra/`, in
its instructions and its functions' attributes, with its escapes decoded, which holds the class
names of the fixtures and the models.

`dynGoldenRead` checks the goldens it reads back, compiled
(`StrataPythonTestExtra/DynReadTest.lean`); this test reads every other `.dyn` file, in the typed
environment, which extends `Py`, and each must read.  The reader reads each, since a scan of a
file's quotes would miss a string after a quote in a quoted name or in a comment:
`StrataPythonTest/Dyn/class_names/decoded.dyn` holds a class name after such a name, one with an
escaped tab and one in an attribute, which this test must find.  Here rather than in
`StrataPythonTest/`, so that a change to a file alone runs the test again. -/

namespace StrataPython.PyCoreEnvClassNameTest

open Strata.Dyn
open StrataPython.Dyn
open StrataPython.Dyn.ClassNameParts (agrees constants)

#guard ["", ".", "..", "a.", ".a", "a..b", "\t", "a\tb.c", "a.\t", "\x00", "a\\.b", "\"",
  "str", "builtins.str", "botocore.client.EC2", "probe.M", "probe.Nope", "é.猫", "a．猫"].all agrees

/-- Every string of at most `n` of the characters `cs`. -/
private meta def strings (cs : List Char) : Nat → List String
  | 0 => [""]
  | n + 1 => "" :: (strings cs n).flatMap fun s => cs.map fun c => s.push c

#guard (strings ['.', 'a', '\t', '\n', 'é', '𝒳'] 5).all agrees

-- Every `.dyn` file but the goldens, which the walk finds, reads, and the corpus holds
-- `decoded.dyn`'s three class names.
#eval show IO Unit from do
  let sentinels := ["Quoted.C", "Tab\tbed.C", "Attr.C"]
  let goldens := Std.HashSet.ofArray ((← GoldenRead.goldenFiles).map (·.path.toString))
  let mut found : List String := []
  let mut skipped := 0
  for root in ["StrataPythonTest", "StrataPythonTestExtra"] do
    for f in ← (root : System.FilePath).walkDir do
      if f.extension != some "dyn" then continue
      if goldens.contains f.toString then
        skipped := skipped + 1
        continue
      let m ← match ← Module.read PyCoreEnv.env (← IO.FS.readFile f) f.toString with
        | .ok m => pure m
        | .error e => throw (.userError s!"{f}: does not read:\n{e}")
      for s in constants m.raw do
        if sentinels.contains s then found := s :: found
        unless agrees s do throw (.userError s!"{f}: the splits differ on {s.quote}")
  unless skipped == goldens.size do
    throw (.userError s!"the walk finds {skipped} of the {goldens.size} goldens")
  for s in sentinels do
    unless found.contains s do throw (.userError s!"no string constant is {s.quote}")

end StrataPython.PyCoreEnvClassNameTest
