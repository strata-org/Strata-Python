/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Sem.Proto.Attrs
-- The `#guard`s below run as compiled code.
meta import StrataPython.Dyn.Sem.Proto.Attrs

set_option autoImplicit false

/-!
# The buckets of an identity table

`Proto.bucketFind?` and `Proto.bucketSet` on a bucket that holds several objects, as one does when
their address hashes are equal. Numbers stand for the objects, and `==` for their identity.
-/

namespace StrataPython.Dyn.Sem.IdTableTest

open StrataPython.Dyn.Sem

/-- The identity of the numbers that stand for objects. -/
def same (a b : Nat) : Id Bool := pure (a == b)

/-- A bucket of two objects. -/
def bucket : Array (Nat × String) := #[(1, "a"), (2, "b")]

#guard Id.run (Proto.bucketFind? same bucket 1) == some "a"
#guard Id.run (Proto.bucketFind? same bucket 2) == some "b"
#guard Id.run (Proto.bucketFind? same bucket 3) == none
#guard Id.run (Proto.bucketFind? same (#[] : Array (Nat × String)) 1) == none
#guard Id.run (Proto.bucketSet same bucket 2 "c") == #[(1, "a"), (2, "c")]
#guard Id.run (Proto.bucketSet same bucket 1 "c") == #[(1, "c"), (2, "b")]
#guard Id.run (Proto.bucketSet same bucket 3 "c") == #[(1, "a"), (2, "b"), (3, "c")]
#guard Id.run (Proto.bucketSet same #[] 3 "c") == #[(3, "c")]

end StrataPython.Dyn.Sem.IdTableTest
