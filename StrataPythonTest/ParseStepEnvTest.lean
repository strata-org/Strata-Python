/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataPython.ReadPython

meta section

/-! # The environment of the parse step

`StrataPython.parseStepEnv` gives the parse step's Python process its environment: without the
empty entries of `PYTHONPATH`, which Python reads as the current directory, whether `PYTHONPATH`
comes from a given environment or from the caller's. -/

namespace StrataPython.ParseStepEnvTest

open StrataPython

-- The caller's environment: its `PYTHONPATH` is set again without its empty entries.
#guard parseStepEnv none none == #[]
#guard parseStepEnv none (some "") == #[("PYTHONPATH", some "")]
#guard parseStepEnv none (some ":") == #[("PYTHONPATH", some "")]
#guard parseStepEnv none (some "a::b:") == #[("PYTHONPATH", some "a:b")]
#guard parseStepEnv none (some ".:lib") == #[("PYTHONPATH", some ".:lib")]

-- A given environment: its other entries stay, in their order, and its last `PYTHONPATH` entry
-- decides; an unset one leaves `PYTHONPATH` unset, whatever the caller's.
#guard parseStepEnv (some #[("A", some "1"), ("PYTHONPATH", some ":x:"), ("B", none)]) (some "y") ==
  #[("A", some "1"), ("B", none), ("PYTHONPATH", some "x")]
#guard parseStepEnv (some #[("PYTHONPATH", none)]) (some "y") == #[]
#guard parseStepEnv (some #[("PYTHONPATH", some "a"), ("PYTHONPATH", some "b::")]) none ==
  #[("PYTHONPATH", some "b")]
#guard parseStepEnv (some #[("A", some "1")]) (some "y") == #[("A", some "1")]

end StrataPython.ParseStepEnvTest
