/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.Factory
public import Strata.Languages.Core.Identifiers
import Strata.Languages.Core.Factory
import StrataPython.Regex.ReToCore

public section
namespace StrataPython
open Strata

-------------------------------------------------------------------------------

/-- Metadata for Python factory synthesized expressions. -/
private abbrev pyFactoryLoc : ExprSourceLoc := ExprSourceLoc.synthesized "python-factory"

/-
## Python regex verification — factory functions

These factory functions provide `concreteEval` implementations that call
`pythonRegexToCore` to translate Python regex pattern strings into SMT-LIB
regex expressions at verification time.

### Architecture

Python's `re.compile` is a semantic no-op in the Laurel pipeline — it returns
the pattern string unchanged.  The actual compilation to SMT-LIB regex happens
at the point of matching (`re.fullmatch`, `re.match`, `re.search`), where the
match mode is known.

This is important because `pythonRegexToCore` produces *different* regex
expressions depending on the mode -- in particular, it handles anchors (`^`/`$`)
by generating a union of anchor-activation variants with appropriate `.*`
wrapping (see `ReToCore.lean`).  Compiling once at `re.compile` time would
require knowing the eventual match mode, which is not available.

### Factory functions

Each call to `re.fullmatch(pattern, s)` (and similarly `re.match`/`re.search`)
causes the following factory functions to call `pythonRegexToCore` via
`concreteEval`:

1. **`re_pattern_is_error(pattern)`** and **`re_pattern_error_msg(pattern)`**
   — Parse the pattern; the first returns `true` for a malformed
   pattern, and the second returns its error message (`""` when there is none).
   Unimplemented features count as no error because Python would succeed at
   runtime; the mode-specific factory staying uninterpreted provides a sound
   over-approximation for those cases.  Both have built-in types only; the
   prelude combines them into `re_pattern_error(pattern) : Error`, checks it
   first, and returns `exception(err)` for pattern errors, modeling Python's
   `re.error`.

2. **`re_fullmatch_bool(pattern, s)`** (or `re_match_bool`/`re_search_bool`) —
   Compiles the pattern with the correct `MatchMode` and returns
   `Str.InRegEx(s, compiled_regex)` on success, or `.none` on failure (leaving
   the function uninterpreted as a `Bool` UF).  Since pattern errors are already
   caught by `re_pattern_is_error`, the `.none` case here only fires for
   unimplemented features (e.g. `\S`, `\d`), producing `unknown` VCs — a sound
   over-approximation.

   Critically, an uninterpreted `Bool` UF does not cause SMT theory-combination
   errors.  The previous design used `re_*_str` (returning `RegLan`) as the
   uninterpreted fallback, but cvc5 rejects uninterpreted `RegLan` UFs with
   "Regular expression terms are not supported in theory combination".

The repeated parse is defensible because `pythonRegexToCore` is fast enough -- it
runs at translation time, not solver time, and keeps the factory functions
orthogonal.

-/


open Lambda LTy.Syntax LExpr.SyntaxMono

-- Bool-valued factory.  See architecture comment above.
private def mkModeBoolFunc (name : String) (mode : MatchMode) :
    LFunc Core.CoreLParams :=
    { name := name,
      typeArgs := [],
      inputs := [("pattern", mty[string]), ("s", mty[string])],
      output := mty[bool],
      attr := #[.evalIfValue 0],
      concreteEval := some
        (fun md _ args => match args with
          | [LExpr.strConst _ pattern, sExpr] => do
            -- The regex compiler parses a Lean string (its `RegexAST` holds `Char`s), and a pattern
            -- with a lone surrogate, which an SMT-LIB string can hold, has none: the call is left
            -- unevaluated, so it stays uninterpreted.
            let pattern ← pattern.toString?
            let (regexExpr, maybe_err) := pythonRegexToCore pattern mode
            match maybe_err with
            | none => .some (LExpr.mkApp md (.op md "Str.InRegEx" (some
                mty[string → (regex → bool)])) [sExpr, regexExpr.replaceMetadata (fun _ => md)])
            | some _ => .none
          | _ => .none)
      }

def reFullmatchBoolFunc : LFunc Core.CoreLParams :=
  mkModeBoolFunc "re_fullmatch_bool" .fullmatch
def reMatchBoolFunc     : LFunc Core.CoreLParams :=
  mkModeBoolFunc "re_match_bool"     .match
def reSearchBoolFunc    : LFunc Core.CoreLParams :=
  mkModeBoolFunc "re_search_bool"    .search

-- The parse error message of a malformed pattern; `none` when the pattern
-- parses or only uses unimplemented features.
private def rePatternErrorMsg? (pattern : String) : Option String :=
  -- mode irrelevant: errors come from parseTop before mode-specific compilation
  match (pythonRegexToCore pattern .fullmatch).2 with
  | some (ParseError.patternError msg ..) => some (toString msg)
  | _ => none

-- A factory function from a pattern string to `output`; on a string constant it returns `eval` of
-- the pattern's parse error message, and is left unevaluated when `eval` gives `none`.
private def mkRePatternFunc (name : String) (output : LMonoTy)
    (eval : ExprSourceLoc → Option String → Option (LExpr Core.CoreLParams.mono)) :
    LFunc Core.CoreLParams :=
    { name := name,
      typeArgs := [],
      inputs := [("pattern", mty[string])],
      output := output,
      attr := #[.evalIfValue 0],
      concreteEval := some
        (fun md _ args => match args with
          | [LExpr.strConst _ s] => do
            -- A pattern with a surrogate has no Lean string, so it is left unevaluated.
            let s ← s.toString?
            eval md (rePatternErrorMsg? s)
          | _ => .none)
      }

def rePatternIsErrorFunc : LFunc Core.CoreLParams :=
  mkRePatternFunc "re_pattern_is_error" mty[bool] fun loc msg? => some (.boolConst loc msg?.isSome)

-- A message with a code point at or above U+30000 has no Core string, so the call is left
-- unevaluated.
def rePatternErrorMsgFunc : LFunc Core.CoreLParams :=
  mkRePatternFunc "re_pattern_error_msg" mty[string] fun loc msg? =>
    (SmtStr.ofString? (msg?.getD "")).map fun v => .strConst loc v

-- Guard for exponent-driven factory functions (`int_pow`, `int_rshift`).
-- Lean's `Nat.pow` panics when the exponent exceeds `UInt32.max`, and even
-- well below that a large exponent materializes gigabyte-scale bignums that
-- freeze `pyInterpret`. Refuse to fold when the exponent is out of range or
-- negative — the call stays symbolic (`.none`), matching the pre-CR
-- behavior for pathological inputs. 10 000 is well below `UInt32.max` and
-- keeps the resulting bignum bounded to reasonable memory.
private def maxPowExponent : Int := 10000

-- Integer exponentiation with constant folding via concreteEval.
-- Forward-declared before CoreOnlyDelimiter in PythonLaurelCorePrelude so
-- PPow can reference it. The factory provides the concreteEval implementation.
def intPowFunc : LFunc Core.CoreLParams :=
    { name := "int_pow",
      typeArgs := [],
      inputs := [("base", mty[int]), ("exp", mty[int])],
      output := mty[int],
      concreteEval := some
        (fun md _ args => match args with
          | [b, e] => match LExpr.denoteInt b, LExpr.denoteInt e with
            | some bv, some ev =>
              if 0 ≤ ev ∧ ev ≤ maxPowExponent then
                .some (LExpr.intConst md (bv ^ ev.toNat))
              else .none
            | _, _ => .none
          | _ => .none)
      }

-- Float exponentiation (uninterpreted). Used for negative integer exponents
-- where Python returns a float (e.g. 2 ** -3 = 0.125).
-- This function should NOT be mapped to any real-based power functions in solvers, since float power is imprecise.
def floatPowFunc : LFunc Core.CoreLParams :=
    { name := "float_pow",
      typeArgs := [],
      inputs := [("base", mty[real]), ("exp", mty[real])],
      output := mty[real]
      }

-- Integer right shift with constant folding via concreteEval.
-- Computes floor(x / 2^n) for 0 <= n <= maxPowExponent, avoiding
-- Int.SafeDiv preconditions and Nat.pow's out-of-range panic on huge `n`.
def intRshiftFunc : LFunc Core.CoreLParams :=
    { name := "int_rshift",
      typeArgs := [],
      inputs := [("x", mty[int]), ("n", mty[int])],
      output := mty[int],
      concreteEval := some
        (fun md _ args => match args with
          | [x, n] => match LExpr.denoteInt x, LExpr.denoteInt n with
            | some xv, some nv =>
              if 0 ≤ nv ∧ nv ≤ maxPowExponent then
                .some (LExpr.intConst md (xv / (2 ^ nv.toNat)))
              else .none
            | _, _ => .none
          | _ => .none)
      }

-- Bitwise AND/OR/XOR on arbitrary-precision ints.
--
-- Python's semantics on negatives is two's-complement over an infinite bit
-- width. Lean's `Int` has no native bitwise operator; only `Nat` does. We
-- therefore fold only the non-negative case (both operands >= 0), where
-- `Nat.land`/`Nat.lor`/`Nat.xor` agree with Python. Any negative operand
-- returns .none, leaving the call symbolic — the same fallback style
-- `int_pow` uses for negative exponents.
--
-- Positives cover every current test in the differential corpus's
-- `binary_bitwise` section; extending to negatives is a straightforward
-- follow-up (add more match arms here) if a test needs it.
private def foldNonNegBinop (md : Core.CoreLParams.Metadata) (args : List (LExpr
    Core.CoreLParams.mono))
    (op : Nat → Nat → Nat) : Option (LExpr Core.CoreLParams.mono) :=
  match args with
  | [x, y] => match LExpr.denoteInt x, LExpr.denoteInt y with
    | some xv, some yv =>
      if xv ≥ 0 ∧ yv ≥ 0 then
        .some (LExpr.intConst md ((op xv.toNat yv.toNat) : Int))
      else .none
    | _, _ => .none
  | _ => .none

def intBandFunc : LFunc Core.CoreLParams :=
    { name := "int_band",
      typeArgs := [],
      inputs := [("x", mty[int]), ("y", mty[int])],
      output := mty[int],
      concreteEval := some (fun md _ args => foldNonNegBinop md args Nat.land)
      }

def intBorFunc : LFunc Core.CoreLParams :=
    { name := "int_bor",
      typeArgs := [],
      inputs := [("x", mty[int]), ("y", mty[int])],
      output := mty[int],
      concreteEval := some (fun md _ args => foldNonNegBinop md args Nat.lor)
      }

def intBxorFunc : LFunc Core.CoreLParams :=
    { name := "int_bxor",
      typeArgs := [],
      inputs := [("x", mty[int]), ("y", mty[int])],
      output := mty[int],
      concreteEval := some (fun md _ args => foldNonNegBinop md args Nat.xor)
      }

def RuntimeFactory : Factory Core.CoreLParams := .ofArray
    #[
      reFullmatchBoolFunc,
      reMatchBoolFunc,
      reSearchBoolFunc,
      rePatternIsErrorFunc,
      rePatternErrorMsgFunc,
      intPowFunc,
      floatPowFunc,
      intRshiftFunc,
      intBandFunc,
      intBorFunc,
      intBxorFunc
    ]

/-- Core.Factory extended with regex factory functions. -/
def PythonFactory : @Lambda.Factory Core.CoreLParams :=
    Core.Factory.append RuntimeFactory.toArray
end StrataPython
end -- public section

-------------------------------------------------------------------------------
