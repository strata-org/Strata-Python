/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataPythonTest.Admission.Speed

/-! # How the admission pass's time grows, on its longest programs

Runs the heartbeat check of `StrataPythonTest/Admission/Speed.lean`, whose doc says what it checks,
in Lean's interpreter, on the programs marked `heavy`: those whose runs take the longest. So this
file and `AdmissionSpeedTest.lean`, which checks the others, take about as long, and run in
parallel. It needs CPython, which parses the generated programs. -/

#eval StrataPython.AdmissionSpeedTest.checkHeartbeats "AdmissionSpeedHeavyTest" (heavy := true)
