/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
import StrataLaurel.Implementation.Grammar.LaurelGrammar
import StrataLaurel.Implementation.Grammar.ConcreteToAbstractTreeTranslator
public import StrataLaurel.Implementation.LaurelAST
public import StrataDDM.AST
public import StrataDDM.Integration.Lean.HashCommands -- shake: keep

open Strata
namespace StrataPython

/--
Python prelude declarations expressed in Laurel grammar.
Converted from PythonLaurelCorePrelude.lean (Core dialect) to Laurel dialect.

Core-specific constructs that Laurel does not support:
- `inline` keyword: noted in comments
- Labels on requires/ensures/assert/assume: noted in nearby comments
- Axioms: commented out
- `mutual`/`end` blocks: flattened (Laurel does not support mutual blocks)
-/
def pythonRuntimeLaurelPartDDM :=
#strata
program Laurel;


// /////////////////////////////////////////////////////////////////////////////////////

// Exceptions
// TODO: Formalize the exception hierarchy here:
// https://docs.python.org/3/library/exceptions.html#exception-hierarchy
// We use the name "Error" to stand for Python's Exceptions +
// our own special indicator, Unimplemented which is an artifact of
// Strata that indicates that our models is partial.

datatype Error {
  NoError (),
  TypeError (Type_msg : string),
  AttributeError (Attribute_msg : string),
  AssertionError (Assertion_msg : string),
  UnimplementedError (Unimplement_msg : string),
  UndefinedError (Undefined_msg : string),
  IndexError (IndexError_msg : string),
  RePatternError (Re_msg : string)
}

// /////////////////////////////////////////////////////////////////////////////////////

// Any type modelling for Python
// We model Any type of Python as an inductive type in Strata,
// where the value of each type is wrapped around by a constructor.
// In the PythonToLaurel translator, all user-defined variables
// and input/outputs of all user-defined functions are
// translated into variables of this Any type.
// We also add exception constructor for Any type to catch
// errors in the functions that model Python operators that
// appears later in this prelude.
// In this prelude, we model datetime as a single int and assume
// that the conversion from a string constant is handled by the translator.

// Note: Core uses mutual/end blocks for Any and ListAny.
// Laurel does not support mutual blocks, so they are declared separately.

datatype OptionInt {
  OptSome (unwrap: int),
  OptNone ()
}

datatype Any {
  from_None (),
  from_bool (as_bool : bool),
  from_int (as_int : int),
  from_float (as_float : real),
  from_str (as_string : string),
  from_datetime (as_datetime : int),
  from_bytes (as_bytes: string),
  from_DictStrAny (as_Dict: DictStrAny),
  from_ListAny (as_ListAny : ListAny),
  from_ClassInstance (classname : string, instance_attributes: DictStrAny),
  from_Slice(start: int, stop: OptionInt),
  exception (get_error: Error)
}

datatype ListAny {
  ListAny_nil (),
  ListAny_cons (head: Any, tail: ListAny)
}

datatype ListStr {
  ListStr_nil (),
  ListStr_cons (head: string, tail: ListStr)
}

datatype DictStrAny {
  DictStrAny_empty (),
  DictStrAny_cons (key: string, val: Any, tail: DictStrAny)
}


// Regex support — re.Match and re module functions
//
// Models Python's re.Match as a composite (reference) type following the
// module_Class naming convention (re_Match).
//
// The Python-through-Laurel pipeline is entirely Any-typed: all user
// variables and function inputs/outputs are wrapped in the Any datatype.
// Consequently, re_match/re_search/re_fullmatch return Any (from_None
// or from_ClassInstance wrapping a re_Match).  If the pipeline ever
// moves to concrete types, these should return re_Match | None directly.
//
// pos and endpos are sound as 0 / str.len
// for the module-level re.match/re.search/re.fullmatch API which does
// not accept pos/endpos arguments.  If compiled-pattern method calls
// with explicit pos/endpos are supported later, those values must be
// threaded through.
//
// Methods that depend on capture groups (group, start, end, span,
// groups, lastindex, lastgroup) are uninterpreted because SMT-LIB's
// string theory has no capture group support.  This is a sound
// over-approximation: the solver treats them as abstract, so
// verification results involving these will be inconclusive rather
// than unsound.
//
// Python signatures:
//   re.compile(pattern: str) -> re.Pattern
//   re.match(pattern: str | re.Pattern, string: str) -> re.Match | None
//   re.search(pattern: str | re.Pattern, string: str) -> re.Match | None
//   re.fullmatch(pattern: str | re.Pattern, string: str) -> re.Match | None
//
// Architecture:
//
// re.compile is a semantic no-op — it returns the pattern string unchanged.
// The mode-specific factory functions re_fullmatch_bool, re_match_bool,
// re_search_bool each compile a pattern+string pair to a Bool via
// pythonRegexToCore, so anchors (^/$) are handled correctly per mode.
// Their concreteEval fires when the pattern is a string literal; on
// unsupported patterns it returns .none, leaving an uninterpreted Bool UF
// (which produces `unknown` gracefully rather than a cvc5 theory-combination
// error).
//
// On match, we return a from_ClassInstance wrapping a concrete re_Match
// with pos=0 and endpos=str.len(s), which is sound for the module-level
// API (no pos/endpos parameters).
//
// Mode-specific factory functions are declared via RuntimeFactory (with concreteEval
// for literal pattern expansion), not in this prelude, to avoid duplicate
// definitions.

composite re_Match {
  var re_match_string : string
  var re_match_pos : int
  var re_match_endpos : int
}

// re.Match methods — uninterpreted (capture groups are beyond SMT-LIB)
procedure re_Match_group (self : re_Match, n : int) : string;
procedure re_Match_start (self : re_Match, n : int) : int;
procedure re_Match_end   (self : re_Match, n : int) : int;
procedure re_Match_span_start (self : re_Match, n : int) : int;
procedure re_Match_span_end   (self : re_Match, n : int) : int;
procedure re_Match_lastindex  (self : re_Match) : int;
procedure re_Match_lastgroup  (self : re_Match) : string;
procedure re_Match_groups     (self : re_Match) : ListStr;

procedure re_pattern_is_error(pattern : string) : bool
  external;
procedure re_pattern_error_msg(pattern : string) : string
  external;

// `RePatternError(msg)` for a malformed pattern, `NoError()` otherwise.
// Transparent so that it is inlined and the factory functions fold on constants.
procedure re_pattern_error(pattern : string) : Error
  return if re_pattern_is_error(pattern)
    then RePatternError(re_pattern_error_msg(pattern))
    else NoError();

// The _bool variants are also factory functions (not inlined here) so that
// unsupported patterns leave an uninterpreted Bool UF rather than an
// uninterpreted RegLan UF.  An uninterpreted Bool UF produces `unknown`
// gracefully; an uninterpreted RegLan UF causes cvc5 theory-combination errors.
procedure re_fullmatch_bool(pattern : string, s : string) : bool
  external;
procedure re_match_bool(pattern : string, s : string) : bool
  external;
procedure re_search_bool(pattern : string, s : string) : bool
  external;

procedure Str.InRegEx(s: string, r: Core regex): bool external;
procedure Str.Length(s: string): int external;
procedure Str.Substr(s: string, start: int, len: int): string external;

// /////////////////////////////////////////////////////////////////////////////////////


procedure mk_re_Match(s : string) : Any
  return from_ClassInstance("re_Match",
    DictStrAny_cons("re_match_string", from_str(s),
      DictStrAny_cons("re_match_pos", from_int(0),
        DictStrAny_cons("re_match_endpos", from_int(Str.Length(s)),
          DictStrAny_empty()))));

// re.compile is a no-op: returns the pattern string unchanged.
procedure re_compile(pattern : Any) : Any
  requires Any..isfrom_str(pattern)
  return pattern;

procedure re_fullmatch(pattern : Any, s : Any) : Any
  requires Any..isfrom_str(pattern) && Any..isfrom_str(s)
  return if Error..isRePatternError(re_pattern_error(Any..as_string!(pattern)))
    then exception(re_pattern_error(Any..as_string!(pattern)))
    else if re_fullmatch_bool(Any..as_string!(pattern), Any..as_string!(s))
        then mk_re_Match(Any..as_string!(s))
        else from_None();

procedure re_match(pattern : Any, s : Any) : Any
  requires Any..isfrom_str(pattern) && Any..isfrom_str(s)
  return if Error..isRePatternError(re_pattern_error(Any..as_string!(pattern)))
    then exception(re_pattern_error(Any..as_string!(pattern)))
    else if re_match_bool(Any..as_string!(pattern), Any..as_string!(s))
        then mk_re_Match(Any..as_string!(s))
        else from_None();

procedure re_search(pattern : Any, s : Any) : Any
  requires Any..isfrom_str(pattern) && Any..isfrom_str(s)
  return if Error..isRePatternError(re_pattern_error(Any..as_string!(pattern)))
    then exception(re_pattern_error(Any..as_string!(pattern)))
    else if re_search_bool(Any..as_string!(pattern), Any..as_string!(s))
        then mk_re_Match(Any..as_string!(s))
        else from_None();

// /////////////////////////////////////////////////////////////////////////////////////
//Functions that we provide to Python user
//to write assertions/contracts about about types of variables

procedure isBool (v: Any) : Any
  return from_bool (Any..isfrom_bool(v));

procedure isInt (v: Any) : Any
  return from_bool (Any..isfrom_int(v));

procedure isFloat (v: Any) : Any
  return from_bool (Any..isfrom_float(v));

procedure isString (v: Any) : Any
  return from_bool (Any..isfrom_str(v));

procedure isdatetime (v: Any) : Any
  return from_bool (Any..isfrom_datetime(v));

procedure isDict (v: Any) : Any
  return from_bool (Any..isfrom_DictStrAny(v));

procedure isList (v: Any) : Any
  return from_bool (Any..isfrom_ListAny(v));

procedure isClassInstance (v: Any) : Any
  return from_bool (Any..isfrom_ClassInstance(v));

procedure isInstance_of_Int (v: Any) : Any
  return from_bool (Any..isfrom_int(v) || Any..isfrom_bool(v));

procedure isInstance_of_Float (v: Any) : Any
  return from_bool (Any..isfrom_float(v) || Any..isfrom_int(v) || Any..isfrom_bool(v));

// /////////////////////////////////////////////////////////////////////////////////////
//Functions that we provide to Python user
//to write assertions/contracts about about types of errors
// /////////////////////////////////////////////////////////////////////////////////////

procedure isTypeError (e: Error) : Any
return from_bool (Error..isTypeError(e));

procedure isAttributeError (e: Error) : Any
return from_bool (Error..isAttributeError(e));

procedure isAssertionError (e: Error) : Any
return from_bool (Error..isAssertionError(e));

procedure isUnimplementedError (e: Error) : Any
return from_bool (Error..isUnimplementedError(e));

procedure isUndefinedError (e: Error) : Any
return from_bool (Error..isUndefinedError(e));

procedure isError (e: Error) : bool
return ! Error..isNoError(e);

// /////////////////////////////////////////////////////////////////////////////////////
//The following function convert Any type to bool
//based on the Python definition of truthiness for basic types
// https://docs.python.org/3/library/stdtypes.html
// /////////////////////////////////////////////////////////////////////////////////////

procedure Any_to_bool (v: Any) : bool
return if (Any..isfrom_bool(v)) then Any..as_bool!(v) else
  if (Any..isfrom_None(v)) then false else
  if (Any..isfrom_str(v)) then !(Any..as_string!(v) == "") else
  if (Any..isfrom_int(v)) then !(Any..as_int!(v) == 0) else
  if (Any..isfrom_float(v)) then !(Any..as_float!(v) == 0.0) else
  if (Any..isfrom_DictStrAny(v)) then !(Any..as_Dict!(v) == DictStrAny_empty()) else
  if (Any..isfrom_ListAny(v)) then !(Any..as_ListAny!(v) == ListAny_nil()) else
  <?>;

procedure to_bool_any(v: Any) : Any
return from_bool(Any_to_bool(v));

// /////////////////////////////////////////////////////////////////////////////////////
// ListAny functions
// /////////////////////////////////////////////////////////////////////////////////////

procedure List_len (l : ListAny) : int
return if ListAny..isListAny_nil(l) then 0 else 1 + List_len(ListAny..tail!(l));

procedure List_len_pos(l : ListAny)
  invokeOn List_len(l)
  opaque
  ensures List_len(l) >= 0;

procedure List_contains (l : ListAny, x: Any) : bool
return if ListAny..isListAny_nil(l) then false else (ListAny..head!(l) == x) || List_contains(ListAny..tail!(l), x);

procedure List_extend (l1 : ListAny, l2: ListAny) : ListAny
return if ListAny..isListAny_nil(l1) then l2
  else ListAny_cons(ListAny..head!(l1), List_extend(ListAny..tail!(l1), l2));

procedure List_get_non_neg (l : ListAny, i : int) : Any
  requires i >= 0 && i < List_len(l)
return if ListAny..isListAny_nil(l) then from_None()
  else if  i == 0 then ListAny..head!(l)
  else List_get_non_neg(ListAny..tail!(l), i - 1);

procedure List_get (l : ListAny, i : int) : Any
  requires i >= - List_len(l) && i < List_len(l)
return if i >= 0 then List_get_non_neg(l, i)
  else List_get_non_neg(l, List_len(l) + i);

procedure List_take (l : ListAny, i: int) : ListAny
  requires i >= 0 && i <= List_len(l)
return if ListAny..isListAny_nil(l) then ListAny_nil()
  else if  i == 0 then ListAny_nil()
  else ListAny_cons(ListAny..head!(l), List_take(ListAny..tail!(l), i - 1));

procedure List_take_len(l : ListAny, i: int)
  invokeOn List_len(List_take(l,i))
  opaque
  ensures i >= 0 && i <= List_len(l) ==> List_len(List_take(l,i)) == i;

procedure List_drop (l : ListAny, i: int) : ListAny
  requires i >= 0 && i <= List_len(l)
return if ListAny..isListAny_nil(l) then ListAny_nil()
  else if  i == 0 then l
  else List_drop(ListAny..tail!(l), i - 1);

procedure List_drop_len(l : ListAny, i: int)
  invokeOn List_len(List_drop(l,i))
  opaque
  ensures i >= 0 && i <= List_len(l) ==> List_len(List_drop(l,i)) == List_len(l) - i;

procedure int_max (i1: int, i2: int) : int
return if i1 >= i2 then i1 else i2;

procedure int_min (i1: int, i2: int) : int
return if i1 <= i2 then i1 else i2;

procedure List_slice_non_neg (l : ListAny, start : int, stop: int) : ListAny
  requires start >= 0 && stop >= 0
return if (start >= List_len(l)) || (start >= stop) then ListAny_nil()
  else List_take (List_drop (l, start), int_min(stop, List_len(l))  - start);


procedure List_slice (l : ListAny, start : int, stop: int) : ListAny
return List_slice_non_neg (l,
    if start >= 0 then start else int_max (List_len(l) + start, 0),
    if stop >= 0 then stop else int_max (List_len(l) + stop, 0)
  );

// SMT-LIB str.substr clamps at the end of the string and returns "" for an
// out-of-range start or non-positive length, matching Python's s[start:stop]
// once negative indices are normalized.
procedure Str_slice_non_neg (s : string, start : int, stop: int) : string
  requires start >= 0 && stop >= 0
return Str.Substr(s, start, stop - start);

procedure Str_slice (s : string, start : int, stop: int) : string
return Str_slice_non_neg (s,
    if start >= 0 then start else int_max (Str.Length(s) + start, 0),
    if stop >= 0 then stop else int_max (Str.Length(s) + stop, 0)
  );

procedure List_set_non_neg (l : ListAny, i : int, v: Any) : ListAny
  requires i >= 0 && i < List_len(l)
return if ListAny..isListAny_nil(l) then ListAny_nil()
  else if  i == 0 then ListAny_cons(v, ListAny..tail!(l))
  else ListAny_cons(ListAny..head!(l), List_set_non_neg(ListAny..tail!(l), i - 1, v));

procedure List_set (l : ListAny, i : int, v: Any) : ListAny
  requires i >= - List_len(l) && i < List_len(l)
return if i >= 0 then List_set_non_neg(l, i, v)
  else List_set_non_neg(l, List_len(l) + i, v);

//Require recursive function on int
procedure List_repeat (l: ListAny, n: int): ListAny;

procedure range (start: Any, stop: Any, step: Any) : Any
  requires Any..isfrom_int(start) && Any..isfrom_None(stop) && Any..isfrom_None(step);

// /////////////////////////////////////////////////////////////////////////////////////
// DictStrAny functions
// /////////////////////////////////////////////////////////////////////////////////////

procedure DictStrAny_contains (d : DictStrAny, key: string) : bool
return if DictStrAny..isDictStrAny_empty(d) then false
  else (DictStrAny..key!(d) == key) || DictStrAny_contains(DictStrAny..tail!(d), key);

procedure DictStrAny_get (d : DictStrAny, key: string) : Any
  requires DictStrAny_contains(d, key)
return if  DictStrAny..isDictStrAny_empty(d) then from_None()
  else if DictStrAny..key!(d) == key then DictStrAny..val!(d)
  else DictStrAny_get(DictStrAny..tail!(d), key);

procedure DictStrAny_get_or_none (d : DictStrAny, key: string) : Any
return if DictStrAny_contains(d, key) then DictStrAny_get(d, key)
  else from_None();

procedure Any_get_or_none (dict: Any, key: Any) : Any
  requires Any..isfrom_DictStrAny(dict) && Any..isfrom_str(key)
return DictStrAny_get_or_none(Any..as_Dict!(dict), Any..as_string!(key));

procedure DictStrAny_insert (d : DictStrAny, key: string, val: Any) : DictStrAny
return if DictStrAny..isDictStrAny_empty(d) then DictStrAny_cons(key, val, DictStrAny_empty())
  else if DictStrAny..key!(d) == key then DictStrAny_cons(key, val, DictStrAny..tail!(d))
  else DictStrAny_cons(DictStrAny..key!(d), DictStrAny..val!(d), DictStrAny_insert(DictStrAny..tail!(d), key, val));

procedure DictStrAny_remove (d : DictStrAny, key: string) : DictStrAny
return if DictStrAny..isDictStrAny_empty(d) then DictStrAny_empty()
  else if DictStrAny..key!(d) == key then DictStrAny_remove(DictStrAny..tail!(d), key)
  else DictStrAny_cons(
    DictStrAny..key!(d),
    DictStrAny..val!(d),
    DictStrAny_remove(DictStrAny..tail!(d), key));

procedure ListStr_contains (values: ListStr, value: string) : bool
return if ListStr..isListStr_nil(values) then false
  else ListStr..head!(values) == value ||
    ListStr_contains(ListStr..tail!(values), value);

procedure DictStrAny_keysAllowed (d: DictStrAny, allowed: ListStr) : bool
return if DictStrAny..isDictStrAny_empty(d) then true
  else ListStr_contains(allowed, DictStrAny..key!(d)) &&
    DictStrAny_keysAllowed(DictStrAny..tail!(d), allowed);

procedure Any_get (dictOrList: Any, index: Any): Any
  requires  (Any..isfrom_DictStrAny(dictOrList) && Any..isfrom_str(index) && DictStrAny_contains(Any..as_Dict!(dictOrList), Any..as_string!(index))) ||
            (Any..isfrom_ListAny(dictOrList) && Any..isfrom_int(index) && Any..as_int!(index) >= - List_len(Any..as_ListAny!(dictOrList)) && Any..as_int!(index) < List_len(Any..as_ListAny!(dictOrList)))
return if Any..isfrom_DictStrAny(dictOrList) then
    DictStrAny_get(Any..as_Dict!(dictOrList), Any..as_string!(index))
  else
    List_get(Any..as_ListAny!(dictOrList), Any..as_int!(index));

procedure Any_get_slice (list: Any, index: Any): Any
  requires ((Any..isfrom_ListAny(list) || Any..isfrom_str(list)) && Any..isfrom_Slice(index))
return if Any..isfrom_str(list) then
    from_str(Str_slice(
      Any..as_string!(list),
      Any..start!(index),
      if OptionInt..isOptSome(Any..stop!(index))
      then OptionInt..unwrap!(Any..stop!(index))
      else Str.Length(Any..as_string!(list))))
  else from_ListAny(List_slice(
    Any..as_ListAny!(list),
    Any..start!(index),
    if OptionInt..isOptSome(Any..stop!(index))
    then OptionInt..unwrap!(Any..stop!(index))
    else List_len(Any..as_ListAny!(list))));

procedure Any_get! (dictOrList: Any, index: Any): Any
return if Any..isexception(dictOrList) then dictOrList
  else if Any..isexception(index) then index
  else if !(Any..isfrom_DictStrAny(dictOrList) && Any..isfrom_str(index)) && !(Any..isfrom_ListAny(dictOrList) && Any..isfrom_int(index)) then
    exception (TypeError("Invalid subscription type"))
  else if Any..isfrom_DictStrAny(dictOrList) && Any..isfrom_str(index) && DictStrAny_contains(Any..as_Dict!(dictOrList), Any..as_string!(index)) then
    DictStrAny_get(Any..as_Dict!(dictOrList), Any..as_string!(index))
  else if Any..isfrom_ListAny(dictOrList) && Any..isfrom_int(index) && Any..as_int!(index) >= - List_len(Any..as_ListAny!(dictOrList)) && Any..as_int!(index) < List_len(Any..as_ListAny!(dictOrList)) then
      List_get(Any..as_ListAny!(dictOrList), Any..as_int!(index))
  else
    exception (IndexError("Invalid subscription"));

procedure Any_set (dictOrList: Any, index: Any, val: Any): Any
  requires  (Any..isfrom_DictStrAny(dictOrList) && Any..isfrom_str(index)) ||
            (Any..isfrom_ListAny(dictOrList) && Any..isfrom_int(index) &&
            Any..as_int!(index) >= - List_len(Any..as_ListAny!(dictOrList)) && Any..as_int!(index) < List_len(Any..as_ListAny!(dictOrList)))
return if Any..isfrom_DictStrAny(dictOrList) then
    from_DictStrAny(DictStrAny_insert(Any..as_Dict!(dictOrList), Any..as_string!(index), val))
  else
    from_ListAny(List_set(Any..as_ListAny!(dictOrList), Any..as_int!(index), val));

procedure Any_set! (dictOrList: Any, index: Any, val: Any): Any
return if Any..isexception(dictOrList) then dictOrList
  else if Any..isexception(index) then index
  else if Any..isexception(val) then val
  else if !(Any..isfrom_DictStrAny(dictOrList) && Any..isfrom_str(index)) && !(Any..isfrom_ListAny(dictOrList) && Any..isfrom_int(index)) then
    exception (TypeError("Invalid subscription type"))
  else if Any..isfrom_DictStrAny(dictOrList) && Any..isfrom_str(index) then
    from_DictStrAny(DictStrAny_insert(Any..as_Dict!(dictOrList), Any..as_string!(index), val))
  else if Any..isfrom_ListAny(dictOrList) && Any..isfrom_int(index) &&
          Any..as_int!(index) >= - List_len(Any..as_ListAny!(dictOrList)) && Any..as_int!(index) < List_len(Any..as_ListAny!(dictOrList)) then
    from_ListAny(List_set(Any..as_ListAny!(dictOrList), Any..as_int!(index), val))
  else
    exception (IndexError("Index out of bound"));

procedure Any_sets! (indices: ListAny, dictOrList: Any, val: Any): Any
return if ListAny..isListAny_nil(indices) then dictOrList
  else if ListAny..isListAny_nil(ListAny..tail!(indices)) then Any_set!(dictOrList, ListAny..head!(indices), val)
  else Any_set!(dictOrList, ListAny..head!(indices),
    Any_sets!(ListAny..tail!(indices), Any_get!(dictOrList, ListAny..head!(indices)), val));

// Chained-subscript assignment: models `container[i0][i1]...[in] = val`.
// `indices` is the subscript list [i0, ..., in]. Recurses down the chain, reading
// each intermediate container with `Any_get!`, then rebuilds bottom-up: set the
// deepest index to `val`, then re-set each parent to its updated child. Base cases:
// empty index list returns the container unchanged; a single index is one `Any_set!`.
// Same shape as `Any_sets!` above; the recursive call here is `Any_sets` (this
// procedure).
procedure Any_sets (indices: ListAny, dictOrList: Any, val: Any): Any
return
  if ListAny..isListAny_nil(indices) then dictOrList
  else if ListAny..isListAny_nil(ListAny..tail!(indices)) then Any_set!(dictOrList, ListAny..head!(indices), val)
  else Any_set!(dictOrList, ListAny..head!(indices),
    Any_sets(ListAny..tail!(indices), Any_get!(dictOrList, ListAny..head!(indices)), val));

procedure Any_len (v: Any) : int;
procedure Any_range_to_Any (v: Any) : Any;

procedure Any_len_to_Any (v: Any) : Any
return from_int(Any_len(v));

procedure Any_len_pos(v: Any)
  invokeOn Any_len(v)
  opaque
  ensures Any_len(v) >= 0;

procedure Any_iter_index(iter: Any, index: int) : Any;

procedure PIn (v: Any, dictOrList: Any) : Any
  requires (Any..isfrom_DictStrAny(dictOrList) && Any..isfrom_str(v)) || Any..isfrom_ListAny(dictOrList)
return from_bool(
    if Any..isfrom_DictStrAny(dictOrList) then
      DictStrAny_contains(Any..as_Dict!(dictOrList), Any..as_string!(v))
    else
      List_contains(Any..as_ListAny!(dictOrList), v)
  );

procedure PNotIn ( v: Any, dictOrList: Any) : Any
  requires (Any..isfrom_DictStrAny(dictOrList) && Any..isfrom_str(v)) || Any..isfrom_ListAny(dictOrList)
return from_bool(
    if Any..isfrom_DictStrAny(dictOrList) then
      !DictStrAny_contains(Any..as_Dict!(dictOrList), Any..as_string!(v))
    else
      !List_contains(Any..as_ListAny!(dictOrList), v)
  );

// /////////////////////////////////////////////////////////////////////////////////////
// Python treats some values of different types to be equivalent
// This function models that behavior
// /////////////////////////////////////////////////////////////////////////////////////

procedure is_IntReal (v: Any) : bool;
procedure Any_real_to_int (v: Any) : int;

procedure normalize_any (v : Any) : Any
return if v == from_bool(true) then from_int(1)
  else (if v == from_bool(false) then from_int(0) else
        if Any..isfrom_float(v) && is_IntReal(v) then from_int(Any_real_to_int(v)) else
        v);


// /////////////////////////////////////////////////////////////////////////////////////
// MODELLING PYTHON OPERATIONS
// Note that there is no official document that define the semantic of Python operations
// The model of them in this prelude is based on experiments of basic types
// /////////////////////////////////////////////////////////////////////////////////////


// /////////////////////////////////////////////////////////////////////////////////////
// This function convert an int to a real
// Need to connect to an SMT function
procedure int_to_real (i: int) : real;

// /////////////////////////////////////////////////////////////////////////////////////
// Converting bool to int or real
// Used to in Python binary operators' modelling
procedure bool_to_int (bval: bool) : int
return if bval then 1 else 0;
procedure bool_to_real (b: bool) : real
return if b then 1.0 else 0.0;
procedure int_to_bool (n: int) : bool return !(n == 0);
procedure str_to_bool (s: string) : bool return !(s == "");
procedure list_to_bool (l: ListAny) : bool return !(l == ListAny_nil());
procedure dict_to_bool (d: DictStrAny) : bool;
procedure float_to_bool (f: real) : bool return !(f == 0.0);
procedure Any_set_to_Any (v: Any) : Any;
procedure Any_list_to_Any (v: Any) : Any;
procedure Any_enumerate_to_Any (v: Any) : Any;
procedure Any_dict_to_Any (v: Any) : Any;
procedure Any_sum_to_Any (v: Any) : Any;
procedure Any_isinstance_to_bool (v: Any, t: Any) : bool;
// Unmodeled builtins the resolver remaps to (Resolution.lean builtinContext): declared
// as uninterpreted stubs (sound) so the elaborator's lookupFuncSig finds a signature —
// otherwise a `type(e)`/`abs(x)`/etc. is a hard elaboration failure instead of an opaque
// Any. Arities match the resolver's mkBuiltinSig; params are `Any` per prelude convention.
procedure Any_type_to_Any (obj: Any) : Any;
procedure Any_abs_to_Any (x: Any) : Any;
procedure Any_chr_to_Any (i: Any) : Any;
procedure Any_ord_to_Any (c: Any) : Any;
procedure Any_getattr_to_Any (obj: Any, name: Any) : Any;
procedure Any_setattr_to_Any (obj: Any, name: Any, value: Any) : Any;
procedure to_int_any (v: Any) : Any;
procedure to_float_any (v: Any) : Any;
procedure PDiv (v1: Any, v2: Any) : Any;
procedure Any_max_to_Any (v1: Any, v2: Any) : Any;
procedure Any_min_to_Any (v1: Any, v2: Any) : Any;
procedure Any_hasattr_to_bool (v: Any, attr: Any) : bool;
procedure Any_any_to_bool (v: Any) : bool;
procedure Any_all_to_bool (v: Any) : bool;
procedure Any_zip_to_Any (v1: Any, v2: Any) : Any;
procedure Any_map_to_Any (f: Any, v: Any) : Any;
procedure Any_filter_to_Any (f: Any, v: Any) : Any;
procedure Any_sorted_to_Any (v: Any) : Any;
procedure Any_reversed_to_Any (v: Any) : Any;
procedure Any_tuple_to_Any (v: Any) : Any;
procedure Any_frozenset_to_Any (v: Any) : Any;

// /////////////////////////////////////////////////////////////////////////////////////
// Python floored division and modulo
//
// Core's `/` and `%` on int are Euclidean (`Int.ediv`/`Int.emod`): the
// remainder is always non-negative, so `7 % (-3) == 1` and `7 / (-3) == -2`.
// Python instead specifies *floored* division -- the quotient rounds toward
// negative infinity and the remainder takes the sign of the DIVISOR, so
// `7 // -3 == -3` and `7 % -3 == -2`. See Python Language Reference 6.7:
// `x == (x//y)*y + (x%y)`.
//
// The two agree whenever the divisor is positive (Euclidean already floors
// there). They differ only for a negative divisor with a nonzero remainder,
// where the floored quotient is one less and the floored remainder is shifted
// by the divisor. Both helpers keep the divisor-is-zero case to the caller's
// `requires`, exactly as the raw operators did.
procedure int_floordiv (a: int, b: int) : int
return if b < 0 && a % b != 0 then (a / b) - 1 else a / b;
procedure int_floormod (a: int, b: int) : int
return if b < 0 && a % b != 0 then (a % b) + b else a % b;

// /////////////////////////////////////////////////////////////////////////////////////
// Modelling of Python unary operations
// /////////////////////////////////////////////////////////////////////////////////////

procedure PNeg (v: Any) : Any
return if Any..isexception(v) then v
  else if Any..isfrom_bool(v) then
    from_int(- bool_to_int(Any..as_bool!(v)))
  else if Any..isfrom_int(v) then
    from_int(- Any..as_int!(v))
  else if Any..isfrom_float(v) then
    from_float(- Any..as_float!(v))
  else
    exception(UndefinedError ("Operand Type is not defined"));

// Unary plus is not the identity: Python's `+` applies the numeric coercion
// without changing the value, so `+True` is the int 1, not the bool True.
// Non-numeric operands (str, list, dict, None) raise TypeError in Python.
procedure PPos (v: Any) : Any
return if Any..isexception(v) then v
  else if Any..isfrom_bool(v) then
    from_int(bool_to_int(Any..as_bool!(v)))
  else if Any..isfrom_int(v) then
    from_int(Any..as_int!(v))
  else if Any..isfrom_float(v) then
    from_float(Any..as_float!(v))
  else
    exception(UndefinedError ("Operand Type is not defined"));

procedure PBitNot (v: Any) : Any
return if Any..isexception(v) then v
  else if Any..isfrom_bool(v) then
    from_int(-(bool_to_int(Any..as_bool!(v)) + 1))
  else if Any..isfrom_int(v) then
    from_int(-(Any..as_int!(v) + 1))
  else
    exception(UndefinedError ("Operand Type is not defined"));

procedure PNot (v: Any) : Any
return if Any..isexception(v) then v
  else from_bool(!(Any_to_bool(v)));

// /////////////////////////////////////////////////////////////////////////////////////
// Modelling of Python binary operations
// /////////////////////////////////////////////////////////////////////////////////////

procedure Str.Concat(s: string, s2: string): string external;

procedure PAdd (v1: Any, v2: Any) : Any
return if Any..isexception(v1) then v1 else if Any..isexception(v2) then v2
  else if Any..isfrom_bool(v1) && Any..isfrom_bool(v2) then
    from_int(bool_to_int(Any..as_bool!(v1)) + bool_to_int(Any..as_bool!(v2)))
  else if Any..isfrom_bool(v1) && Any..isfrom_int(v2) then
    from_int(bool_to_int(Any..as_bool!(v1)) + Any..as_int!(v2))
  else if Any..isfrom_int(v1) && Any..isfrom_bool(v2) then
    from_int(Any..as_int!(v1) + bool_to_int(Any..as_bool!(v2)))
  else if Any..isfrom_int(v1) && Any..isfrom_float(v2) then
    from_float(int_to_real(Any..as_int!(v1)) + Any..as_float!(v2))
  else if Any..isfrom_float(v1) && Any..isfrom_bool(v2) then
    from_float(Any..as_float!(v1) + bool_to_real(Any..as_bool!(v2)))
  else if Any..isfrom_int(v1) && Any..isfrom_int(v2) then
    from_int(Any..as_int!(v1) + Any..as_int!(v2))
  else if Any..isfrom_float(v1) && Any..isfrom_int(v2) then
    from_float(Any..as_float!(v1) + int_to_real(Any..as_int!(v2)) )
  else if Any..isfrom_float(v1) && Any..isfrom_float(v2) then
    from_float(Any..as_float!(v1) + Any..as_float!(v2))
  else if Any..isfrom_str(v1) && Any..isfrom_str(v2) then
    from_str(Str.Concat(Any..as_string!(v1),Any..as_string!(v2)))
  else if Any..isfrom_ListAny(v1) && Any..isfrom_ListAny(v2) then
    from_ListAny(List_extend(Any..as_ListAny!(v1),Any..as_ListAny!(v2)))
  else if Any..isfrom_datetime(v1) && Any..isfrom_int(v2) then
    from_datetime((Any..as_datetime!(v1) + Any..as_int!(v2)))
  else
    exception(UndefinedError ("Operand Type is not defined"));

procedure PSub (v1: Any, v2: Any) : Any
return if Any..isexception(v1) then v1 else if Any..isexception(v2) then v2
  else if Any..isfrom_bool(v1) && Any..isfrom_bool(v2) then
    from_int(bool_to_int(Any..as_bool!(v1)) - bool_to_int(Any..as_bool!(v2)))
  else if Any..isfrom_bool(v1) && Any..isfrom_int(v2) then
    from_int(bool_to_int(Any..as_bool!(v1)) - Any..as_int!(v2))
  else if Any..isfrom_int(v1) && Any..isfrom_bool(v2) then
    from_int(Any..as_int!(v1) - bool_to_int(Any..as_bool!(v2)))
  else if Any..isfrom_bool(v1) && Any..isfrom_float(v2) then
    from_float(bool_to_real(Any..as_bool!(v1)) - Any..as_float!(v2))
  else if Any..isfrom_float(v1) && Any..isfrom_bool(v2) then
    from_float(Any..as_float!(v1) - bool_to_real(Any..as_bool!(v2)))
  else if Any..isfrom_int(v1) && Any..isfrom_int(v2) then
    from_int(Any..as_int!(v1) - Any..as_int!(v2))
  else if Any..isfrom_int(v1) && Any..isfrom_float(v2) then
    from_float(int_to_real(Any..as_int!(v1)) - Any..as_float!(v2))
  else if Any..isfrom_float(v1) && Any..isfrom_int(v2) then
    from_float(Any..as_float!(v1) - int_to_real(Any..as_int!(v2)) )
  else if Any..isfrom_float(v1) && Any..isfrom_float(v2) then
    from_float(Any..as_float!(v1) - Any..as_float!(v2))
  else if Any..isfrom_datetime(v1) && Any..isfrom_int(v2) then
    from_datetime(Any..as_datetime!(v1) - Any..as_int!(v2))
  else if Any..isfrom_datetime(v1) && Any..isfrom_datetime(v2) then
    from_int(Any..as_datetime!(v1) - Any..as_datetime!(v2))
  else
    exception(UndefinedError ("Operand Type is not defined"));

procedure string_repeat (s: string, i: int) : string;

procedure PMul (v1: Any, v2: Any) : Any
return if Any..isexception(v1) then v1 else if Any..isexception(v2) then v2
  else if Any..isfrom_bool(v1) && Any..isfrom_bool(v2) then
    from_int(bool_to_int(Any..as_bool!(v1)) * bool_to_int(Any..as_bool!(v2)))
  else if Any..isfrom_bool(v1) && Any..isfrom_int(v2) then
    from_int(bool_to_int(Any..as_bool!(v1)) * Any..as_int!(v2))
  else if Any..isfrom_int(v1) && Any..isfrom_bool(v2) then
    from_int(Any..as_int!(v1) * bool_to_int(Any..as_bool!(v2)))
  else if Any..isfrom_bool(v1) && Any..isfrom_float(v2) then
    from_float(bool_to_real(Any..as_bool!(v1)) * Any..as_float!(v2))
  else if Any..isfrom_float(v1) && Any..isfrom_bool(v2) then
    from_float(Any..as_float!(v1) * bool_to_real(Any..as_bool!(v2)))
  else if Any..isfrom_bool(v1) && Any..isfrom_str(v2) then
    if Any..as_bool!(v1) then v2 else from_str("")
  else if Any..isfrom_str(v1) && Any..isfrom_bool(v2) then
    if Any..as_bool!(v2) then v1 else from_str("")
  else if Any..isfrom_int(v1) && Any..isfrom_int(v2) then
    from_int(Any..as_int!(v1) * Any..as_int!(v2))
  else if Any..isfrom_int(v1) && Any..isfrom_float(v2) then
    from_float(int_to_real(Any..as_int!(v1)) * Any..as_float!(v2))
  else if Any..isfrom_float(v1) && Any..isfrom_int(v2) then
    from_float(Any..as_float!(v1) * int_to_real(Any..as_int!(v2)) )
  else if Any..isfrom_int(v1) && Any..isfrom_str(v2) then
    from_str(string_repeat(Any..as_string!(v2), Any..as_int!(v1)))
  else if Any..isfrom_str(v1) && Any..isfrom_int(v2) then
    from_str(string_repeat(Any..as_string!(v1), Any..as_int!(v2)))
  else if Any..isfrom_int(v1) && Any..isfrom_ListAny(v2) then
    from_ListAny(List_repeat(Any..as_ListAny!(v2), Any..as_int!(v1)))
  else if Any..isfrom_ListAny(v1) && Any..isfrom_int(v2) then
    from_ListAny(List_repeat(Any..as_ListAny!(v1), Any..as_int!(v2)))
  else if Any..isfrom_float(v1) && Any..isfrom_float(v2) then
    from_float(Any..as_float!(v1) * Any..as_float!(v2))
  else
    exception(UndefinedError ("Operand Type is not defined"));

procedure PInvert (v1: Any) : Any;

// Composite ↔ Any bridge stubs (uninterpreted, sound: the value round-trips).
// The resolver's coercion realizer boxes a class instance into Any via the bare
// constructor-style `from_Composite` and recovers the pointer via the accessor-style
// `Any..as_Composite!`. `Composite` cannot be named in the prelude (it is synthesized
// by heapParameterizationPass), so the parameter is typed via `re_Match` — a named
// composite that `compositeRefToComposite` (type-hierarchy pass) flattens to the flat
// `Composite` datatype, so at Core these are `Composite → Any` / `Any → Composite`,
// matching the boxed/unboxed class pointer. (`from_Composite` is BARE, not `Any..`:
// the `Any..` prefix triggers accessor `!`-name-mangling for a constructor-style name.)
procedure Any..as_Composite! (v: Any) : re_Match;
procedure Any..isfrom_Composite (v: Any) : bool;
procedure from_Composite (v: re_Match) : Any;

procedure PFloorDiv (v1: Any, v2: Any) : Any
  requires (Any..isfrom_bool(v2)==>Any..as_bool!(v2)) && (Any..isfrom_int(v2)==>Any..as_int!(v2)!=0)
return if Any..isexception(v1) then v1 else if Any..isexception(v2) then v2
  else if Any..isfrom_bool(v1) && Any..isfrom_bool(v2) then
    from_int( int_floordiv(bool_to_int(Any..as_bool!(v1)), bool_to_int(Any..as_bool!(v2))))
  else if Any..isfrom_bool(v1) && Any..isfrom_int(v2) then
    from_int(int_floordiv(bool_to_int(Any..as_bool!(v1)), Any..as_int!(v2)))
  else if Any..isfrom_int(v1) && Any..isfrom_bool(v2) then
    from_int(int_floordiv(Any..as_int!(v1), bool_to_int(Any..as_bool!(v2))))
  else if Any..isfrom_int(v1) && Any..isfrom_int(v2) then
    from_int(int_floordiv(Any..as_int!(v1), Any..as_int!(v2)))
  else
    exception(UndefinedError ("Operand Type is not defined"));

// /////////////////////////////////////////////////////////////////////////////////////
// Modelling of Python comparision operations
// /////////////////////////////////////////////////////////////////////////////////////

procedure string_lt (s1: string, s2: string) : bool;
procedure string_le (s1: string, s2: string) : bool;
procedure string_gt (s1: string, s2: string) : bool;
procedure string_ge (s1: string, s2: string) : bool;
procedure List_lt (l1: ListAny, l2: ListAny): bool;
procedure List_le (l1: ListAny, l2: ListAny): bool;
procedure List_gt (l1: ListAny, l2: ListAny): bool;
procedure List_ge (l1: ListAny, l2: ListAny): bool;

procedure PLt (v1: Any, v2: Any) : Any
return if Any..isexception(v1) then v1 else if Any..isexception(v2) then v2
  else if Any..isfrom_bool(v1) && Any..isfrom_bool(v2) then
    from_bool(bool_to_int(Any..as_bool!(v1)) < bool_to_int(Any..as_bool!(v2)))
  else if Any..isfrom_bool(v1) && Any..isfrom_int(v2) then
    from_bool(bool_to_int(Any..as_bool!(v1)) < Any..as_int!(v2))
  else if Any..isfrom_int(v1) && Any..isfrom_bool(v2) then
    from_bool(Any..as_int!(v1) < bool_to_int(Any..as_bool!(v2)))
  else if Any..isfrom_bool(v1) && Any..isfrom_float(v2) then
    from_bool(bool_to_real(Any..as_bool!(v1)) < Any..as_float!(v2))
  else if Any..isfrom_float(v1) && Any..isfrom_bool(v2) then
    from_bool(Any..as_float!(v1) < bool_to_real(Any..as_bool!(v2)))
  else if Any..isfrom_int(v1) && Any..isfrom_int(v2) then
    from_bool(Any..as_int!(v1) < Any..as_int!(v2))
  else if Any..isfrom_int(v1) && Any..isfrom_float(v2) then
    from_bool(int_to_real(Any..as_int!(v1)) < Any..as_float!(v2))
  else if Any..isfrom_float(v1) && Any..isfrom_int(v2) then
    from_bool(Any..as_float!(v1) < int_to_real(Any..as_int!(v2)))
  else if Any..isfrom_float(v1) && Any..isfrom_float(v2) then
    from_bool(Any..as_float!(v1) < Any..as_float!(v2))
  else if Any..isfrom_str(v1) && Any..isfrom_str(v2) then
    from_bool(string_lt(Any..as_string!(v1), Any..as_string!(v2)))
  else if Any..isfrom_ListAny(v1) && Any..isfrom_ListAny(v2) then
    from_bool(List_lt(Any..as_ListAny!(v1),Any..as_ListAny!(v2)))
  else if Any..isfrom_datetime(v1) && Any..isfrom_datetime(v2) then
    from_bool(Any..as_datetime!(v1) <Any..as_datetime!(v2))
  else
    exception(UndefinedError ("Operand Type is not defined"));

procedure PLe (v1: Any, v2: Any) : Any
return if Any..isexception(v1) then v1 else if Any..isexception(v2) then v2
  else if Any..isfrom_bool(v1) && Any..isfrom_bool(v2) then
    from_bool(bool_to_int(Any..as_bool!(v1)) <= bool_to_int(Any..as_bool!(v2)))
  else if Any..isfrom_bool(v1) && Any..isfrom_int(v2) then
    from_bool(bool_to_int(Any..as_bool!(v1)) <= Any..as_int!(v2))
  else if Any..isfrom_int(v1) && Any..isfrom_bool(v2) then
    from_bool(Any..as_int!(v1) <= bool_to_int(Any..as_bool!(v2)))
  else if Any..isfrom_bool(v1) && Any..isfrom_float(v2) then
    from_bool(bool_to_real(Any..as_bool!(v1)) <= Any..as_float!(v2))
  else if Any..isfrom_float(v1) && Any..isfrom_bool(v2) then
    from_bool(Any..as_float!(v1) <= bool_to_real(Any..as_bool!(v2)))
  else if Any..isfrom_int(v1) && Any..isfrom_int(v2) then
    from_bool(Any..as_int!(v1) <= Any..as_int!(v2))
  else if Any..isfrom_int(v1) && Any..isfrom_float(v2) then
    from_bool(int_to_real(Any..as_int!(v1)) <= Any..as_float!(v2))
  else if Any..isfrom_float(v1) && Any..isfrom_int(v2) then
    from_bool(Any..as_float!(v1) <= int_to_real(Any..as_int!(v2)))
  else if Any..isfrom_float(v1) && Any..isfrom_float(v2) then
    from_bool(Any..as_float!(v1) <= Any..as_float!(v2))
  else if Any..isfrom_str(v1) && Any..isfrom_str(v2) then
    from_bool(string_le(Any..as_string!(v1), Any..as_string!(v2)))
  else if Any..isfrom_ListAny(v1) && Any..isfrom_ListAny(v2) then
    from_bool(List_le(Any..as_ListAny!(v1),Any..as_ListAny!(v2)))
  else if Any..isfrom_datetime(v1) && Any..isfrom_datetime(v2) then
    from_bool(Any..as_datetime!(v1) <=Any..as_datetime!(v2))
  else
    exception(UndefinedError ("Operand Type is not defined"));

procedure PGt (v1: Any, v2: Any) : Any
return if Any..isexception(v1) then v1 else if Any..isexception(v2) then v2
  else if Any..isfrom_bool(v1) && Any..isfrom_bool(v2) then
    from_bool(bool_to_int(Any..as_bool!(v1)) > bool_to_int(Any..as_bool!(v2)))
  else if Any..isfrom_bool(v1) && Any..isfrom_int(v2) then
    from_bool(bool_to_int(Any..as_bool!(v1)) > Any..as_int!(v2))
  else if Any..isfrom_int(v1) && Any..isfrom_bool(v2) then
    from_bool(Any..as_int!(v1) > bool_to_int(Any..as_bool!(v2)))
  else if Any..isfrom_bool(v1) && Any..isfrom_float(v2) then
    from_bool(bool_to_real(Any..as_bool!(v1)) > Any..as_float!(v2))
  else if Any..isfrom_float(v1) && Any..isfrom_bool(v2) then
    from_bool(Any..as_float!(v1) > bool_to_real(Any..as_bool!(v2)))
  else if Any..isfrom_int(v1) && Any..isfrom_int(v2) then
    from_bool(Any..as_int!(v1) > Any..as_int!(v2))
  else if Any..isfrom_int(v1) && Any..isfrom_float(v2) then
    from_bool(int_to_real(Any..as_int!(v1)) > Any..as_float!(v2))
  else if Any..isfrom_float(v1) && Any..isfrom_int(v2) then
    from_bool(Any..as_float!(v1) > int_to_real(Any..as_int!(v2)))
  else if Any..isfrom_float(v1) && Any..isfrom_float(v2) then
    from_bool(Any..as_float!(v1) > Any..as_float!(v2))
  else if Any..isfrom_str(v1) && Any..isfrom_str(v2) then
    from_bool(string_gt(Any..as_string!(v1), Any..as_string!(v2)))
  else if Any..isfrom_ListAny(v1) && Any..isfrom_ListAny(v2) then
    from_bool(List_gt(Any..as_ListAny!(v1),Any..as_ListAny!(v2)))
  else if Any..isfrom_datetime(v1) && Any..isfrom_datetime(v2) then
    from_bool(Any..as_datetime!(v1) >Any..as_datetime!(v2))
  else
    exception(UndefinedError ("Operand Type is not defined"));

procedure PGe (v1: Any, v2: Any) : Any
return if Any..isexception(v1) then v1 else if Any..isexception(v2) then v2
  else if Any..isfrom_bool(v1) && Any..isfrom_bool(v2) then
    from_bool(bool_to_int(Any..as_bool!(v1)) >= bool_to_int(Any..as_bool!(v2)))
  else if Any..isfrom_bool(v1) && Any..isfrom_int(v2) then
    from_bool(bool_to_int(Any..as_bool!(v1)) >= Any..as_int!(v2))
  else if Any..isfrom_int(v1) && Any..isfrom_bool(v2) then
    from_bool(Any..as_int!(v1) >= bool_to_int(Any..as_bool!(v2)))
  else if Any..isfrom_bool(v1) && Any..isfrom_float(v2) then
    from_bool(bool_to_real(Any..as_bool!(v1)) >= Any..as_float!(v2))
  else if Any..isfrom_float(v1) && Any..isfrom_bool(v2) then
    from_bool(Any..as_float!(v1) >= bool_to_real(Any..as_bool!(v2)))
  else if Any..isfrom_int(v1) && Any..isfrom_int(v2) then
    from_bool(Any..as_int!(v1) >= Any..as_int!(v2))
  else if Any..isfrom_int(v1) && Any..isfrom_float(v2) then
    from_bool(int_to_real(Any..as_int!(v1)) >= Any..as_float!(v2))
  else if Any..isfrom_float(v1) && Any..isfrom_int(v2) then
    from_bool(Any..as_float!(v1) >= int_to_real(Any..as_int!(v2)))
  else if Any..isfrom_float(v1) && Any..isfrom_float(v2) then
    from_bool(Any..as_float!(v1) >= Any..as_float!(v2))
  else if Any..isfrom_str(v1) && Any..isfrom_str(v2) then
    from_bool(string_ge(Any..as_string!(v1), Any..as_string!(v2)))
  else if Any..isfrom_ListAny(v1) && Any..isfrom_ListAny(v2) then
    from_bool(List_ge(Any..as_ListAny!(v1),Any..as_ListAny!(v2)))
  else if Any..isfrom_datetime(v1) && Any..isfrom_datetime(v2) then
    from_bool(Any..as_datetime!(v1) >=Any..as_datetime!(v2))
  else
    exception(UndefinedError ("Operand Type is not defined"));

procedure PEq (v: Any, v': Any) : Any
return from_bool(normalize_any(v) == normalize_any (v'));

procedure PNEq (v: Any, v': Any) : Any
return from_bool(normalize_any(v) != normalize_any (v'));

// /////////////////////////////////////////////////////////////////////////////////////
// Modelling of Python identity comparisons `is` / `is not`
//
// `is` is object identity, NOT equality, so it must not go through
// `normalize_any`: that collapses `from_bool(true)` into `from_int(1)`, which
// is exactly the distinction `is` has to preserve (`True == 1` is true in
// Python, but `True is 1` is false).
//
// These are only used for the *immortal singletons* None/True/False, where
// Python guarantees a unique object per value, so structural equality on the
// `Any` constructor coincides with identity. The translator restricts `is` to
// those three literals (see `PythonToLaurel.lean`); it deliberately does not
// use these for ints, strings or containers, whose identity depends on
// allocation and on CPython interning details that are not language
// guarantees (`1000 is 1000` can be either).
//
// Comparing the `Any` values directly gives the right answer for the
// singletons: `from_bool(true)`, `from_bool(false)` and `from_None()` are
// distinct constructors (or distinct payloads), so no two of them compare
// equal, and each compares equal only to itself.
//
// Like `PEq`/`PNEq`, these are total: every `Any` is comparable, so they never
// introduce an exception and are deliberately NOT in `AnyMaybeExceptionList`.
// Adding them there would make the translator emit a "Check PIs exception"
// proof obligation at every `is`, which is noise for an operator that cannot
// fail.
procedure PIs (v: Any, v': Any) : Any
return from_bool(v == v');

procedure PIsNot (v: Any, v': Any) : Any
return from_bool(v != v');

// /////////////////////////////////////////////////////////////////////////////////////
// Modelling of Python Boolean operations And and Or
// /////////////////////////////////////////////////////////////////////////////////////

procedure PAnd (v1: Any, v2: Any) : Any
return if Any..isexception(v1) then v1 else
  if ! Any_to_bool (v1) then v1 else v2;

procedure POr (v1: Any, v2: Any) : Any
return if Any..isexception(v1) then v1 else
  if Any_to_bool (v1) then v1 else v2;

// /////////////////////////////////////////////////////////////////////////////////////
// Modelling of Python arithmetic and bitwise operations
// /////////////////////////////////////////////////////////////////////////////////////
// int_pow, int_rshift, int_band, int_bor, int_bxor, and float_pow are provided
// by the factory (PyFactory.lean) with concreteEval. Declared here as external
// so the P* wrappers below can reference them; they are filtered during
// Laurel-to-Core translation and the factory provides the Core versions.
procedure int_pow (base: int, exp: int) : int
  external;
procedure int_rshift (x: int, n: int) : int
  external;
procedure int_band (x: int, y: int) : int
  external;
procedure int_bor (x: int, y: int) : int
  external;
procedure int_bxor (x: int, y: int) : int
  external;
procedure float_pow (base: real, exp: real) : real
  external;

procedure PPow (v1: Any, v2: Any) : Any
return if Any..isexception(v1) then v1 else if Any..isexception(v2) then v2
  else if (Any..isfrom_int(v1) && Any..isfrom_int(v2) && Any..as_int!(v2) >= 0) then
    from_int(int_pow(Any..as_int!(v1), Any..as_int!(v2)))
  else if (Any..isfrom_int(v1) && Any..isfrom_int(v2)) then
    from_float(float_pow(int_to_real(Any..as_int!(v1)), int_to_real(Any..as_int!(v2))))
  else if (Any..isfrom_bool(v1) && Any..isfrom_int(v2) && Any..as_int!(v2) >= 0) then
    from_int(int_pow(bool_to_int(Any..as_bool!(v1)), Any..as_int!(v2)))
  else if (Any..isfrom_bool(v1) && Any..isfrom_int(v2)) then
    from_float(float_pow(bool_to_real(Any..as_bool!(v1)), int_to_real(Any..as_int!(v2))))
  else if (Any..isfrom_int(v1) && Any..isfrom_bool(v2)) then
    from_int(int_pow(Any..as_int!(v1), bool_to_int(Any..as_bool!(v2))))
  else
    exception(UnimplementedError("Pow is not defined on these input types"));

procedure PMod (v1: Any, v2: Any) : Any
  requires (Any..isfrom_bool(v2)==>Any..as_bool!(v2)) && (Any..isfrom_int(v2)==>Any..as_int!(v2)!=0)
return if Any..isexception(v1) then v1 else if Any..isexception(v2) then v2
  else if Any..isfrom_bool(v1) && Any..isfrom_bool(v2) then
    from_int( int_floormod(bool_to_int(Any..as_bool!(v1)), bool_to_int(Any..as_bool!(v2))))
  else if Any..isfrom_bool(v1) && Any..isfrom_int(v2) then
    from_int(int_floormod(bool_to_int(Any..as_bool!(v1)), Any..as_int!(v2)))
  else if Any..isfrom_int(v1) && Any..isfrom_bool(v2) then
    from_int(int_floormod(Any..as_int!(v1), bool_to_int(Any..as_bool!(v2))))
  else if Any..isfrom_int(v1) && Any..isfrom_int(v2) then
    from_int(int_floormod(Any..as_int!(v1), Any..as_int!(v2)))
  else
    exception(UndefinedError ("Operand Type is not defined"));

// /////////////////////////////////////////////////////////////////////////////////////
// Modelling of Python bitwise shift operations
// /////////////////////////////////////////////////////////////////////////////////////

procedure PLShift (v1: Any, v2: Any) : Any
return if Any..isexception(v1) then v1 else if Any..isexception(v2) then v2
  else if Any..isfrom_int(v1) && Any..isfrom_int(v2) && Any..as_int!(v2) >= 0 then
    from_int(Any..as_int!(v1) * int_pow(2, Any..as_int!(v2)))
  else if Any..isfrom_bool(v1) && Any..isfrom_int(v2) && Any..as_int!(v2) >= 0 then
    from_int(bool_to_int(Any..as_bool!(v1)) * int_pow(2, Any..as_int!(v2)))
  else if Any..isfrom_int(v1) && Any..isfrom_bool(v2) then
    from_int(Any..as_int!(v1) * int_pow(2, bool_to_int(Any..as_bool!(v2))))
  else if Any..isfrom_bool(v1) && Any..isfrom_bool(v2) then
    from_int(bool_to_int(Any..as_bool!(v1)) * int_pow(2, bool_to_int(Any..as_bool!(v2))))
  else
    exception(UndefinedError ("Operand Type is not defined"));

procedure PRShift (v1: Any, v2: Any) : Any
return if Any..isexception(v1) then v1 else if Any..isexception(v2) then v2
  else if Any..isfrom_int(v1) && Any..isfrom_int(v2) && Any..as_int!(v2) >= 0 then
    from_int(int_rshift(Any..as_int!(v1), Any..as_int!(v2)))
  else if Any..isfrom_bool(v1) && Any..isfrom_int(v2) && Any..as_int!(v2) >= 0 then
    from_int(int_rshift(bool_to_int(Any..as_bool!(v1)), Any..as_int!(v2)))
  else if Any..isfrom_int(v1) && Any..isfrom_bool(v2) then
    from_int(int_rshift(Any..as_int!(v1), bool_to_int(Any..as_bool!(v2))))
  else if Any..isfrom_bool(v1) && Any..isfrom_bool(v2) then
    from_int(int_rshift(bool_to_int(Any..as_bool!(v1)), bool_to_int(Any..as_bool!(v2))))
  else
    exception(UndefinedError ("Operand Type is not defined"));

// /////////////////////////////////////////////////////////////////////////////////////
// Modelling of Python bitwise AND / OR / XOR
// /////////////////////////////////////////////////////////////////////////////////////
//
// Delegate to `int_band` / `int_bor` / `int_bxor`, which the factory folds
// concretely for non-negative operands. Two's-complement negatives stay
// symbolic (concreteEval returns .none for those inputs).
//
// The `bool op bool` branch returns `from_bool(...)`, not `from_int(...)`,
// because CPython preserves the `bool` type for bitwise operations on two
// booleans (unlike `<<`/`>>`, which always return `int` even for
// `bool << bool`). Modelling `True & True` as `from_int(1)` would break
// downstream `isfrom_bool` checks (equality is unaffected: `PEq` compares
// through `normalize_any`, which maps `from_bool(true)` to `from_int(1)`).

procedure PBitAnd (v1: Any, v2: Any) : Any
return if Any..isexception(v1) then v1 else if Any..isexception(v2) then v2
  else if Any..isfrom_int(v1) && Any..isfrom_int(v2) then
    from_int(int_band(Any..as_int!(v1), Any..as_int!(v2)))
  else if Any..isfrom_bool(v1) && Any..isfrom_int(v2) then
    from_int(int_band(bool_to_int(Any..as_bool!(v1)), Any..as_int!(v2)))
  else if Any..isfrom_int(v1) && Any..isfrom_bool(v2) then
    from_int(int_band(Any..as_int!(v1), bool_to_int(Any..as_bool!(v2))))
  else if Any..isfrom_bool(v1) && Any..isfrom_bool(v2) then
    from_bool(Any..as_bool!(v1) && Any..as_bool!(v2))
  else
    exception(UndefinedError ("Operand Type is not defined"));

procedure PBitOr (v1: Any, v2: Any) : Any
return if Any..isexception(v1) then v1 else if Any..isexception(v2) then v2
  else if Any..isfrom_int(v1) && Any..isfrom_int(v2) then
    from_int(int_bor(Any..as_int!(v1), Any..as_int!(v2)))
  else if Any..isfrom_bool(v1) && Any..isfrom_int(v2) then
    from_int(int_bor(bool_to_int(Any..as_bool!(v1)), Any..as_int!(v2)))
  else if Any..isfrom_int(v1) && Any..isfrom_bool(v2) then
    from_int(int_bor(Any..as_int!(v1), bool_to_int(Any..as_bool!(v2))))
  else if Any..isfrom_bool(v1) && Any..isfrom_bool(v2) then
    from_bool(Any..as_bool!(v1) || Any..as_bool!(v2))
  else
    exception(UndefinedError ("Operand Type is not defined"));

procedure PBitXor (v1: Any, v2: Any) : Any
return if Any..isexception(v1) then v1 else if Any..isexception(v2) then v2
  else if Any..isfrom_int(v1) && Any..isfrom_int(v2) then
    from_int(int_bxor(Any..as_int!(v1), Any..as_int!(v2)))
  else if Any..isfrom_bool(v1) && Any..isfrom_int(v2) then
    from_int(int_bxor(bool_to_int(Any..as_bool!(v1)), Any..as_int!(v2)))
  else if Any..isfrom_int(v1) && Any..isfrom_bool(v2) then
    from_int(int_bxor(Any..as_int!(v1), bool_to_int(Any..as_bool!(v2))))
  else if Any..isfrom_bool(v1) && Any..isfrom_bool(v2) then
    from_bool(Any..as_bool!(v1) != Any..as_bool!(v2))
  else
    exception(UndefinedError ("Operand Type is not defined"));

// /////////////////////////////////////////////////////////////////////////////////////
// Modelling some datetime-related Python operations, for testing purpose
// /////////////////////////////////////////////////////////////////////////////////////

procedure to_string(a: Any) : string;

procedure to_string_any(a: Any) : Any
return from_str(to_string(a));

procedure datetime_strptime(dtstring: Any, format: Any) : Any;

procedure datetime_tostring_cancel(dt: Any)
  invokeOn datetime_strptime(to_string_any(dt), from_str ("%Y-%m-%d"))
  opaque
  ensures datetime_strptime(to_string_any(dt), from_str ("%Y-%m-%d")) == dt;

procedure datetime_date(d: Any) returns (ret: Any, error: Error)
  requires Any..isfrom_datetime(d) summary "(Origin_datetime_date_Requires)d_type"
  opaque
  ensures Any..isfrom_datetime(ret) && Any..as_datetime!(ret) <= Any..as_datetime!(d) summary "ret_type"
{
  var timedt: int;
  if Any..isfrom_datetime(d) then {
    // summary "timedt_le";
    assume timedt <= Any..as_datetime!(d);
    ret := from_datetime(timedt);
    error := NoError()
  }
  else {
    ret := from_None();
    error := TypeError("Input must be datetime")
  }
};

procedure datetime_now(tz: Any) returns (ret: Any)
  opaque
  ensures Any..isfrom_datetime(ret) summary "ret_type"
{
  var d: int;
  ret := from_datetime(d)
};

procedure timedelta_func(days: Any, hours: Any) returns (delta : Any, maybe_except: Error)
  requires Any..isfrom_None(days) || Any..isfrom_int(days) summary "(Origin_timedelta_Requires)"
  requires Any..isfrom_None(hours) || Any..isfrom_int(hours) summary "(Origin_timedelta_Requires)hours_type"
  requires Any..isfrom_int(days) ==> Any..as_int!(days)>=0 summary "(Origin_timedelta_Requires)days_pos"
  requires Any..isfrom_int(hours) ==> Any..as_int!(hours)>=0 summary "(Origin_timedelta_Requires)hours_pos"
  opaque
  ensures Any..isfrom_int(delta) && Any..as_int!(delta)>=0 summary "ret_pos"
{
  var days_i : int := 0;
  if Any..isfrom_int(days) then {
        days_i := Any..as_int!(days)
  };
  var hours_i : int := 0;
  if Any..isfrom_int(hours) then {
        hours_i := Any..as_int!(hours)
  };
  delta := from_int ((((days_i * 24) + hours_i) * 3600) * 1000000)
};

// /////////////////////////////////////////////////////////////////////////////////////
// For testing purpose
// /////////////////////////////////////////////////////////////////////////////////////

procedure test_helper_procedure(req_name : Any, opt_name : Any) returns (ret: Any, maybe_except: Error)
  requires req_name == from_str("foo") summary "(Origin_test_helper_procedure_Requires)req_name_is_foo"
  requires (Any..isfrom_None(opt_name)) || (Any..isfrom_str(opt_name)) summary "(Origin_test_helper_procedure_Requires)req_opt_name_none_or_str"
  requires (opt_name == from_None()) || (opt_name == from_str("bar")) summary "(Origin_test_helper_procedure_Requires)req_opt_name_none_or_bar"
  opaque
  ensures (Error..isNoError(maybe_except)) summary "ensures_maybe_except_none"
{
  assert req_name == from_str("foo") summary "assert_name_is_foo";
  assert (Any..isfrom_None(opt_name)) || (Any..isfrom_str(opt_name)) summary "assert_opt_name_none_or_str";
  assert (opt_name == from_None()) || (opt_name == from_str("bar")) summary "assert_opt_name_none_or_bar";
  assume (Error..isNoError(maybe_except)) // summary "assume_maybe_except_none"
};

procedure print(msg : Any, opt : Any, sep : Any, end : Any, file : Any, flush : Any) returns ();

#end

/--
Parse the Laurel DDM prelude into a Laurel Program.
-/

-- Runtime functions that may propagate exception values encoded as Any.
-- These functions return `Any` where the value might be `exception(...)`.
-- Used to determine which procs can elevate their caller's grade to `.err`.
-- (HashSet for the elaborator's membership check; includes the bitwise operators.)
public def AnyMaybeExceptionList : Std.HashSet String :=
  (["Any_get!", "Any_set!", "Any_sets!", "PPos", "PNeg", "PBitNot", "PNot", "PAdd", "PSub", "PMul",
    "PFloorDiv", "PLt", "PLe", "PGt", "PGe", "PPow", "PMod", "PLShift", "PRShift",
    "PBitAnd", "PBitOr", "PBitXor", "PAnd", "POr"]
   : List String).foldl (fun s n => s.insert n) {}

/-- The source file the runtime's Laurel part is attributed to: its procedures are library code,
    so no check of theirs is a user's primary location. -/
public def pythonRuntimeLaurelPartFile : Strata.Uri := .file "StrataPython/PythonRuntimeLaurelPart.lean"

public def pythonRuntimeLaurelPart : Laurel.LaurelProgram :=
  match Laurel.TransM.run
      pythonRuntimeLaurelPartFile
      (Laurel.parseProgram pythonRuntimeLaurelPartDDM) (synthesized := true) with
  | .ok p => p
  | .error e => dbg_trace s!"SOUND BUG: Failed to parse Python runtime Laurel part: {e}"; default

end StrataPython
