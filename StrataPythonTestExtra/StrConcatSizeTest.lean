/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataPythonTest.Util.SemDiff

set_option autoImplicit false

/-! # Agreement of f-string joins and string addition

A two-part f-string and string addition must return the same text at 2^24 and 2^24 + 1
characters. The empty suffix in the first case is a field, so that case also uses
`BUILD_STRING`. Keep the large strings local so the trace does not have to print them.
-/

namespace StrataPython.StrConcatSizeTest

/-- The same operands go through `BUILD_STRING` and string addition. -/
private meta def program : String := r#"def check():
    prefix = 'a'
    for _ in range(24):
        prefix = prefix + prefix
    for suffix in ('', 'b'):
        joined = f'{prefix}{suffix}'
        added = prefix + suffix
        print(len(joined), joined == added)

check()
"#

#eval IO.FS.withTempDir fun tmp => do
  let path := tmp / "str_concat_size.py"
  IO.FS.writeFile path program
  let .trace trace ← SemDiff.runOurs path |
    throw <| IO.userError "the str-concat boundary program was rejected"
  let expected := "16777216 True\n16777217 True\n"
  let some (output, rest) := SemDiff.splitOutput trace |
    throw <| IO.userError s!"missing stdout in str-concat boundary trace:\n{trace}"
  unless output == expected && rest.startsWith "--- outcome\nok\n" &&
      (SemDiff.gapOf trace).isNone && (SemDiff.faultOf trace).isNone do
    throw <| IO.userError s!"str-concat boundary: expected lengths and equality:\n{expected}\ntrace:\n{trace}"
  IO.print output

end StrataPython.StrConcatSizeTest
