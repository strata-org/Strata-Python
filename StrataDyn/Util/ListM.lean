/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

set_option autoImplicit false

/-!
# A monadic search by position

`firstFalseIdxM p n` runs `p` on the positions `0, …, n - 1` in order and stops at the first one for
which it gives `false`.
-/

namespace Strata.Dyn

@[expose] public section

universe u

/-- From position `i`, with `fuel` above the positions left, the first position below `n` for which
`p` gives `false`, after `p` has run on each position before it; `none` if there is none.  It is
`@[specialize]`, so that a caller's test `p` is compiled into the loop and called directly. -/
@[specialize] def firstFalseIdxFrom {m : Type → Type u} [Monad m] (p : Nat → m Bool) (n : Nat) :
    Nat → Nat → m (Option Nat)
  | 0, _ => pure none
  | fuel + 1, i =>
    if i < n then do if ← p i then firstFalseIdxFrom p n fuel (i + 1) else pure (some i)
    else pure none

/-- The first position below `n` for which `p` gives `false`, after `p` has run on each position
before it; `none` if `p` gives `true` on every position. -/
@[specialize] def firstFalseIdxM {m : Type → Type u} [Monad m] (p : Nat → m Bool) (n : Nat) : m (Option Nat) :=
  firstFalseIdxFrom p n n 0

end

end Strata.Dyn
