/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import Std.Data.HashSet

set_option autoImplicit false

/-!
# Values in order, each once, with membership in constant time

`Seen` keeps values in the order they were first pushed, each once, beside the set of them.  A
push of a value it holds changes nothing; cutting it back to a prefix erases from the set what
follows the prefix, none of which the prefix holds, as each value is there once.  Each operation
costs what it pushes or drops, so a run of pushes and cuts back costs what it pushed.
-/

namespace Strata.Dyn

@[expose] public section

variable {β : Type} [BEq β] [Hashable β]

/-- Values in the order first pushed, each once, and the set of them. -/
structure Seen (β : Type) [BEq β] [Hashable β] where
  items : Array β := #[]
  set : Std.HashSet β := {}

/-- `s` with `x` last, unless it holds `x`. -/
def Seen.push (s : Seen β) (x : β) : Seen β :=
  if s.set.contains x then s else ⟨s.items.push x, s.set.insert x⟩

/-- Whether `s` holds `x`. -/
def Seen.contains (s : Seen β) (x : β) : Bool := s.set.contains x

/-- How many values `s` holds. -/
def Seen.size (s : Seen β) : Nat := s.items.size

/-- `s` cut back to its first `n` values. -/
def Seen.take (s : Seen β) (n : Nat) : Seen β :=
  ⟨s.items.take n, (s.items.extract n s.items.size).foldl (·.erase ·) s.set⟩

end

end Strata.Dyn
