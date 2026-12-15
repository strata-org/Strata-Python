/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import Std.Data.HashSet

set_option autoImplicit false

/-!
# Each element once, in order

`List.firstOccurrences`: `List.eraseDups` by a hash set, linear rather than quadratic.
-/

public section

/-- `xs` with each element once, at its first occurrence. -/
def List.firstOccurrences {α : Type} [BEq α] [Hashable α] (xs : List α) : List α :=
  (xs.foldl (init := (#[], (∅ : Std.HashSet α))) fun (acc, seen) x =>
    if seen.contains x then (acc, seen) else (acc.push x, seen.insert x)).1.toList

end
