/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.PyCoreEnv.RowsDefs
import all StrataPython.Dyn.PyCoreEnv.RowsDefs
import all StrataDyn.Base
import all StrataDyn.Env
import all StrataPython.Dyn.Env
import all StrataPython.Dyn.PyCoreEnv

set_option autoImplicit false

/-! # Operations by name, compiled

`Operation.ofName?` scans the operations, which the kernel reduces; compiled code reads the hash
map of their names instead (`Operation.ofName?_eq_byName`), since no two operations share a name
(`names_distinct`).  So the operation of a name is the one of that name (`Operation.ofName?_name`),
and each operation is the one of its own (`Operation.ofName?_row`).  The kernel decides that from
the rows' names, which only these imports let it see: `base.callCode`'s and the generated
references' bodies.  One fact of a row is stated here too:
`pyc.isFresh` is admitted only in an `ensures` clause (`Operation.isFresh_admit`). -/

namespace StrataPython.Dyn.PyCoreEnv

open Strata.Dyn (Name)

public section

/-- No two operations share an environment name. -/
private theorem names_distinct : (Operation.all.toList.map fun o => (o.row.name, o)).Pairwise
    (fun a b => (a.1 == b.1) = false) :=
  of_decide_eq_true (by dyn_kernel_rfl)

/-- **The scan by name is the hash map's lookup.** -/
@[csimp] theorem Operation.ofName?_eq_byName : @Operation.ofName? = @Operation.ofNameByName := by
  funext n
  unfold Operation.ofName? Operation.ofNameByName byName
  cases h : Operation.all.find? (·.row.name == n) with
  | some o =>
    exact (Std.HashMap.getElem?_ofList_of_mem (k := o.row.name)
      (Array.find?_some (p := fun x : Operation => x.row.name == n) h) names_distinct
      (List.mem_map.mpr ⟨o, Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some h), rfl⟩)).symm
  | none =>
    refine (Std.HashMap.getElem?_ofList_of_contains_eq_false ?_).symm
    simp only [List.map_map, List.contains_eq_any_beq, List.any_eq_false, List.mem_map,
      Function.comp_def]
    rintro _ ⟨o, ho, rfl⟩
    have := Array.find?_eq_none.mp h o (Array.mem_toList_iff.mp ho)
    simpa [BEq.comm] using this

/-- **`Operation.ofName?` reads back the operation's own name.** -/
theorem Operation.ofName?_name {n : Name} {o : Operation} (h : Operation.ofName? n = some o) :
    o.row.name = n :=
  eq_of_beq (Array.find?_some (p := fun x : Operation => x.row.name == n) h)

/-- `pyc.isFresh` is admitted only in an `ensures` clause. -/
theorem Operation.isFresh_admit : Operation.isFresh.row.admit = .only .ensures := by rfl

/-- **Each operation is the one of its name.** -/
theorem Operation.ofName?_row (o : Operation) : Operation.ofName? o.row.name = some o := by
  rw [Operation.ofName?_eq_byName]
  exact Std.HashMap.getElem?_ofList_of_mem (BEq.rfl : o.row.name == o.row.name) names_distinct
    (List.mem_map_of_mem (f := fun op : Operation => (op.row.name, op))
      (Array.mem_toList_iff.mpr (Operation.mem_all o)))

end

end StrataPython.Dyn.PyCoreEnv
