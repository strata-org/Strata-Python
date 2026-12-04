/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
import all StrataDyn.Lower.Sites
meta import all StrataDyn.Lower.Sites
import StrataDyn.Lower.Verify
meta import StrataDyn.Lower.Verify
meta import StrataDyn.Lower.Convert.Names

set_option autoImplicit false

/-! # Obligations against an inventory of sites

The status of each kind of verifier result, covers and solver errors included; an inventory's
headers and entries in each form, a label holding `: ` and a label listed twice; the malformed
ones refused; a comparison in which each kind of difference shows: a listed label proved, one
refuted where unknown is expected, one with no obligation or too many, an unlisted one not
proved, a timeout or an error where not proved is expected, a count other than the pinned one,
and a run without results.
-/

namespace Strata.Dyn.SitesTest

open Strata.Dyn.Lower.Sites

/-! ## Statuses -/

private def result (property : Imperative.PropertyType)
    (outcome : Except Core.VCError Core.VCOutcome) : Core.VCResult :=
  { obligation := { label := "l", property, assumptions := [], obligation := default,
                    metadata := .empty }
    outcome }

private def checks (satisfiability validity : Core.SMT.Result) : Except Core.VCError Core.VCOutcome :=
  .ok { satisfiabilityProperty := satisfiability, validityProperty := validity }

#guard (Status.of (result .assert (checks .unknown .unsat))).name == "pass"
#guard (Status.of (result .assert (checks .unknown (.sat [])))).name == "refuted"
#guard (Status.of (result .assert (checks .unknown .unknown))).name == "unknown"
#guard (Status.of (result .assert (checks .unsat .unsat))).name == "pass"
#guard (Status.of (result .assert (checks (.err "e") .unsat))).name == "error"
#guard (Status.of (result .assert (checks .unknown (.err "e")))).name == "error"
#guard (Status.of (result .assert (.error (.solverTimeout "t")))).name == "incomplete"
#guard (Status.of (result .assert (.error (.encoding "e")))).name == "error"
#guard (Status.of (result .assert (.error (.solverCrash "c")))).name == "error"
#guard (Status.of (result .cover (checks (.sat []) .unknown))).name == "pass"
#guard (Status.of (result .cover (checks .unsat .unknown))).name == "refuted"
#guard (Status.of (result .cover (checks .unknown .unknown))).name == "unknown"
#guard (Status.of { result .assert (checks .unknown .unsat) with checkMode := .bugFinding }).name ==
  "error"

/-! ## Inventories -/

private def inventory : String :=
  "#route symexec\n#timeout 30\n#obligations 7\n# a comment\n\nproperty.assert#0\n\
  +cfgLoopElimAssert_entry_head.0_0\n=unknown property.assert#1#0\n\
  +callElimAssert_property.requires.0: a message; with spaces\nproperty.assert#0\n"

private def parsed : Inventory :=
  { route := some "symexec", timeout := some 30, obligations := some 7
    entries := #[("property.assert#0", .notProved), ("cfgLoopElimAssert_entry_head.0_0", .is .pass),
      ("property.assert#1#0", .is .unknown),
      ("callElimAssert_property.requires.0: a message; with spaces", .is .pass),
      ("property.assert#0", .notProved)] }

#guard (Inventory.parse inventory).toOption == some parsed

/-- Why the inventory `text` is malformed, if it is. -/
private def malformed (text : String) : Option String :=
  match Inventory.parse text with
  | .error e => some e
  | .ok _ => none

#guard malformed "=maybe x" == some "`=maybe x`: maybe is not one of pass, refuted, unknown, incomplete"
#guard malformed "=error x" == some "`=error x`: error is not one of pass, refuted, unknown, incomplete"
#guard malformed "=unknown" == some "`=unknown`: =STATUS takes a label"
#guard malformed "+" == some "`+`: no label"
#guard malformed "x\n+x" == some "x: listed with two expectations"
#guard malformed "#timeout 5\n#timeout 5" == some "`#timeout 5`: given twice"
#guard malformed "#obligations many" == some "`#obligations many`: not a value of this header"
#guard malformed "#timeout 30 s" == some "`#timeout 30 s`: this header takes one value"
#guard malformed "#route" == some "`#route`: this header takes one value"
#guard (Inventory.parse "#timeout  30 \t").toOption == some { timeout := some 30 }

/- A line is read without the blanks at its ends, a carriage return included, and a status is
split from its label at any blanks; a label keeps its inner blanks. -/
private def plainEntries : Inventory :=
  { obligations := some 3
    entries := #[("fault.a#0", .notProved), ("fault.b#1", .is .refuted),
      ("callElimAssert_p.requires.0: a  message", .is .pass)] }

#guard (Inventory.parse "#obligations 3\r\nfault.a#0\r\n=refuted fault.b#1\r\n\
  +callElimAssert_p.requires.0: a  message\r\n").toOption == some plainEntries
#guard (Inventory.parse " #obligations 3 \nfault.a#0 \n=refuted \t fault.b#1\t\n\
  + callElimAssert_p.requires.0: a  message ").toOption == some plainEntries
-- A header's words are split on any whitespace, a carriage return between them included.
#guard (Inventory.parse "#timeout\r5\n").toOption.map (·.timeout) == some (some 5)

/- A Lean caller builds an inventory with `Inventory.make`, which refuses what the parser
refuses: an entry that expects an error, and a label with two expectations. -/
#guard Inventory.make none none none #[("b", .is .error)] matches
  .error "b: an error is a run that did not finish, which no entry expects"
#guard Inventory.make none none none #[("b", .notProved), ("b", .is .pass)] matches
  .error "b: listed with two expectations"
#guard (Inventory.make none none (some 2) #[("b", .notProved), ("b", .notProved)]).toOption ==
  (Inventory.parse "#obligations 2\nb\nb\n").toOption

/- A request's route and timeout against an inventory's headers (`Lower.Verify.runTimeout`),
the one check the command line and a caller in Lean share: either side's value, the two
agreeing where both are given, and only the route `symexec`. -/
private def headers (text : String) : Inventory := (Inventory.parse text).toOption.getD .empty

#guard (Lower.Verify.runTimeout (headers "#timeout 30\n") none none).toOption == some (some 30)
#guard (Lower.Verify.runTimeout (headers "#timeout 30\n") none (some 30)).toOption == some (some 30)
#guard (Lower.Verify.runTimeout .empty (some "symexec") (some 7)).toOption == some (some 7)
#guard (Lower.Verify.runTimeout (headers "#timeout 30\n") none (some 5)) matches
  Except.error "--timeout 5 differs from the inventory's #timeout 30"
#guard (Lower.Verify.runTimeout (headers "#route usp\n") none none) matches
  Except.error "the route is symexec, not `usp`"
#guard (Lower.Verify.runTimeout (headers "#route symexec\n") (some "wp") none) matches
  Except.error "--route wp differs from the inventory's #route symexec"

/-! ## Clause messages in labels

A label writes its clause's message on one line and injectively (`Convert.messageText`): `%`,
`|`, `\` and the control characters as `%` and two hexadecimal digits, and a last space too, so
that an inventory line lists the label as it is. -/

#guard Convert.messageText "the count grows by one" == "the count grows by one"
#guard Convert.messageText "the result\nis one" == "the result%0ais one"
#guard Convert.messageText "50% | a\\b\t" == "50%25 %7c a%5cb%09"
#guard Convert.messageText "ends in a space " == "ends in a space%20"
#guard Convert.messageText "inner  spaces kept" == "inner  spaces kept"
#guard (Inventory.parse ".toy.zero!property@ensures.0: the result%0ais one\n").toOption ==
  some { entries := #[(".toy.zero!property@ensures.0: the result%0ais one", .notProved)] }

-- A site or a name is written on one line too, and an empty message keeps its colon, which an
-- inventory line keeps.
#guard Convert.siteText ".toy.a\nb" == ".toy.a%0ab"
#guard Convert.siteText ".toy.f" == ".toy.f"
#guard Convert.messageSuffix none == ""
#guard Convert.messageSuffix (some "") == ":"
#guard Convert.messageSuffix (some "ok") == ": ok"

-- A comment's `#` is followed by a blank or nothing; a label of a procedure named by a number
-- starts with `#` and is an entry.
#guard (Inventory.parse "#42!fault.a#0\n# a comment\n#\n#\tanother\n").toOption ==
  some { entries := #[("#42!fault.a#0", .notProved)] }

/-! ## Comparisons -/

private def texts (inv : Inventory) (results : Array (String × Status)) : List String :=
  let lines := compare inv results
  (lines.map (·.text)).toList ++ [(verdict inv results lines).text]

/- The expected outcome: each listed label as listed, the twice-listed one in both its
procedures, everything else proved, as many obligations as pinned. -/
#guard texts parsed
    #[("property.assert#0", .refuted), ("cfgLoopElimAssert_entry_head.0_0", .pass),
      ("property.assert#1#0", .unknown), ("other", .pass),
      ("callElimAssert_property.requires.0: a message; with spaces", .pass),
      ("property.assert#0", .unknown), ("another", .pass)] ==
  ["SITE property.assert#0: refuted, unknown (expected 2 × refuted or unknown) ok",
   "SITE cfgLoopElimAssert_entry_head.0_0: pass (expected pass) ok",
   "SITE property.assert#1#0: unknown (expected unknown) ok",
   "SITE callElimAssert_property.requires.0: a message; with spaces: pass (expected pass) ok",
   "SITES 7 obligations of 7 pinned: pass 4, refuted 1, unknown 2, incomplete 0, error 0: OK"]

/- Every kind of site difference at once, and a count other than the pinned one. -/
#guard texts parsed
    #[("property.assert#0", .pass), ("cfgLoopElimAssert_entry_head.0_0", .incomplete),
      ("property.assert#1#0", .refuted), ("property.assert#1#0", .refuted), ("other", .error),
      ("other", .pass)] ==
  ["SITE property.assert#0: pass (expected 2 × refuted or unknown) DIFF",
   "SITE cfgLoopElimAssert_entry_head.0_0: incomplete (expected pass) DIFF",
   "SITE property.assert#1#0: refuted, refuted (expected unknown) DIFF",
   "SITE callElimAssert_property.requires.0: a message; with spaces: missing (expected pass) DIFF",
   "SITE other: error, pass (expected unlisted, pass) DIFF",
   "SITES 6 obligations of 7 pinned: pass 2, refuted 2, unknown 0, incomplete 1, error 1: \
    DIFF count, 5 site difference(s)"]

/- One obligation too many for a label listed once, though each has the expected status. -/
#guard texts { entries := #[("policy", .is .unknown)] } #[("policy", .unknown), ("policy", .unknown)] ==
  ["SITE policy: unknown, unknown (expected unknown) DIFF",
   "SITES 2 obligations (count not pinned): pass 0, refuted 0, unknown 2, incomplete 0, error 0: \
    DIFF 1 site difference(s)"]

/- A timeout or an error is not "not proved": only `=incomplete` admits a timeout, nothing an
error. -/
#guard texts { entries := #[("a", .notProved), ("b", .notProved), ("c", .is .incomplete)] }
    #[("a", .incomplete), ("b", .error), ("c", .incomplete)] ==
  ["SITE a: incomplete (expected refuted or unknown) DIFF",
   "SITE b: error (expected refuted or unknown) DIFF",
   "SITE c: incomplete (expected incomplete) ok",
   "SITES 3 obligations (count not pinned): pass 0, refuted 0, unknown 0, incomplete 2, error 1: \
    DIFF 2 site difference(s)"]

/- No result never matches, even an inventory that expects none. -/
#guard !(verdict { obligations := some 0 } #[] (compare {} #[])).ok
#guard (verdict {} #[("a", .pass)] (compare {} #[("a", .pass)])).ok

end Strata.Dyn.SitesTest
