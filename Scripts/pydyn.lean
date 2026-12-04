/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
import StrataPython.Cli
import StrataPython.Dyn.Cli
import StrataPython.Dyn.Verify.Cli
import StrataDyn.Lower.Verify

/-! # `pydyn`: the Python-on-Dyn command-line tool

`pydyn SUBCOMMAND ARG` runs one of:

* `dyn FILE`: the Dyn translation of a `.py` or Python Ion file, from
  `StrataPython.Dyn.Cli`.
* `canonical FILE`: the same translation, with every function in canonical form, from
  `StrataPython.Dyn.Cli`.
* `read FILE`: a printed Dyn module read back and printed again, from
  `StrataPython.Dyn.Cli`.
* `pyspec SEARCH_PATH MODULE`: the IR modules of a PySpec model module and the model modules it
  imports, from `StrataPython.Dyn.Cli`.
* `run FILE`: the trace of a run of a `.py` file with the Python semantics, from
  `StrataPython.Dyn.Cli`.
* `features FILE`: the Python features a Python Ion file uses, from
  `StrataPython.Cli`.
* `verify --runtimes DIR --python PY --python-path P`: the report of one verify request on
  standard input, from `StrataPython.Dyn.Verify.Cli`, which reads its own flags, so that every
  problem with them is exit 2.
* `verify-core FILE`: a debugging aid, the outcomes of Strata's verifier on a Core program,
  against an inventory of its sites, from `StrataDyn.Lower.Verify`.

`--help` and `SUBCOMMAND --help` print usage. -/

def commands : List Command :=
  [ StrataPython.Dyn.Cli.dynCommand,
    StrataPython.Dyn.Cli.canonicalCommand,
    StrataPython.Dyn.Cli.readCommand,
    StrataPython.Dyn.Cli.pyspecCommand,
    StrataPython.Dyn.Cli.runCommand,
    StrataPython.Cli.pyFeaturesCommand,
    StrataPython.Dyn.Verify.verifyCommand,
    Strata.Dyn.Lower.Verify.verifyCoreCommand ]

def commandMap : Std.HashMap String Command :=
  commands.foldl (init := {}) fun m c => m.insert c.name c

public def main (args : List String) : IO Unit :=
  match args with
  | "verify" :: rest => StrataPython.Dyn.Verify.verifyMainArgs rest
  | _ => runCommandMap commandMap [{ name := "pydyn", commands }] args
