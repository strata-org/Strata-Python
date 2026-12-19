/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataPythonTest.Admission.Speed
meta import StrataPythonTest.Util.Python
meta import StrataPythonTest.Dyn.TestUtil

/-! # How the admission pass's time grows

Runs the checks of `StrataPythonTest/Admission/Speed.lean`, whose doc says what they check. First
its time check, as compiled code, through `admissionTests speed`: its last line must be
`AdmissionSpeedTest: K of the N programs stay within their time bound`, for the N programs and the
K of them whose time bound is checked, which are all N with `ADMISSION_SPEED_TIME=1`. Then its
heartbeat check, in Lean's interpreter, of the programs that `AdmissionSpeedHeavyTest.lean` doesn't
check. It needs CPython, which parses the generated programs. The test runs the executable as it is
in `.lake/build/bin`: `lake test` rebuilds it, but before a direct run of this file, run
`lake build admissionTests`. It writes the measured times to
`.lake/build/testMeasurements/AdmissionSpeedTest.txt`, which the release build prints. -/

open StrataPython (withPython)
open StrataPython.Dyn
open StrataPython.AdmissionSpeedTest (checkHeartbeats programCount timedCount)

-- Without `ADMISSION_SPEED_TIME=1`, the time bounds of three programs are checked (`alwaysTimed`).
#guard timedCount false = 3

#eval withPython fun _ => do
  let all := (← IO.getEnv "ADMISSION_SPEED_TIME") == some "1"
  TestUtil.runTestExe "admissionTests" (args := #["speed"]) (lastLine := true)
    (output := some (".lake" / "build" / "testMeasurements" / "AdmissionSpeedTest.txt")) do
    return s!"AdmissionSpeedTest: {timedCount all} of the {programCount} programs stay within \
      their time bound\n"

#eval checkHeartbeats "AdmissionSpeedTest" (heavy := false)
