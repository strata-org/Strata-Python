/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Scope

set_option autoImplicit false

/-!
# An expression as text

`Unparse.text pn e` is the text of the Python expression `e` as CPython 3.12's `ast.unparse`
writes it, with its private names mangled as the compiler mangles them in the class `pn`
(`x: __T` in a method of `C` reads `_C__T`): names, attribute names and a lambda's parameter
names, but not keyword argument names.  It follows `ast.unparse`'s precedence table, so it
adds exactly its parentheses.  The translator uses it for the annotations that CPython never
evaluates (`docs/PythonToDyn.md` §6.7).

Strings are handled as lists of code points, because a `str` constant may hold a lone surrogate
(`"\ud800"`), which a Lean `String` can't hold: the AST then gives the constant's code points
(`ConStringCp`).  Two differences from `ast.unparse` remain.  A string's `repr` escapes the
characters Python holds not printable, and this module knows them, as of CPython 3.12's Unicode
15.0, only up to the unassigned code points, which it keeps as they are.  And a lone surrogate in
an f-string's format specification, which `ast.unparse` writes as it is, is written as its `\u`
escape.

A corpus test compares the text of every annotation of the translator's corpus with CPython's
own (`StrataPythonTest/Dyn/annotation_text.py`).
-/

namespace StrataPython.Dyn.Unparse

open StrataPython (expr arguments arg keyword comprehension constant)
open StrataDDM (SourceRange)
open StrataPython.Dyn.PyScope (mangle)

public section

/-! ## Precedence

`ast.unparse`'s `_Precedence`, as numbers: an expression is put in parentheses when the place
it is written in demands a higher precedence than its own. -/

def pNamedExpr : Nat := 1
def pTuple : Nat := 2
def pYield : Nat := 3
def pTest : Nat := 4
def pOr : Nat := 5
def pAnd : Nat := 6
def pNot : Nat := 7
def pCmp : Nat := 8
def pExpr : Nat := 9
def pBXor : Nat := 10
def pBAnd : Nat := 11
def pShift : Nat := 12
def pArith : Nat := 13
def pTerm : Nat := 14
def pFactor : Nat := 15
def pPower : Nat := 16
def pAwait : Nat := 17
def pAtom : Nat := 18

/-- The next precedence, `_Precedence.next`: the atom's is the highest. -/
def next (p : Nat) : Nat := min (p + 1) pAtom

/-- `s`, in parentheses if `cond`. -/
def parensIf (cond : Bool) (s : String) : String := if cond then s!"({s})" else s

/-! ## Literals -/

/-- `n`'s hexadecimal digits, lowercase, at least `width` of them. -/
def hex (width : Nat) (n : Nat) : String :=
  let ds := (Nat.toDigits 16 n)
  String.ofList (List.replicate (width - ds.length) '0' ++ ds)

/-- Whether Python holds the code point `n` printable (`str.isprintable`), up to the unassigned
code points: not a control, format, separator other than the space, surrogate or private-use
character.  A printable code point is a `Char`. -/
def printable (n : Nat) : Bool :=
  if n < 0x20 || n == 0x7f then false
  else if n < 0x7f then true
  else if n < 0xa0 then false
  else !(n == 0xa0 || n == 0xad || n == 0x1680 || (0x2000 ≤ n && n ≤ 0x200f) ||
    (0x2028 ≤ n && n ≤ 0x202f) || (0x205f ≤ n && n ≤ 0x2064) || (0x2066 ≤ n && n ≤ 0x206f) ||
    n == 0x3000 || n == 0xfeff || (0xfff9 ≤ n && n ≤ 0xfffb) ||
    (0x600 ≤ n && n ≤ 0x605) || n == 0x61c || n == 0x6dd || n == 0x70f || n == 0x180e ||
    n == 0x890 || n == 0x891 || n == 0x8e2 || n == 0x110bd || n == 0x110cd ||
    (0x13430 ≤ n && n ≤ 0x1343f) || (0x1bca0 ≤ n && n ≤ 0x1bca3) ||
    (0x1d173 ≤ n && n ≤ 0x1d17a) || n == 0xe0001 || (0xe0020 ≤ n && n ≤ 0xe007f) ||
    (0xd800 ≤ n && n ≤ 0xf8ff) || (0xf0000 ≤ n))

/-- The escape of a code point that Python's `unicode_escape` codec writes: `\t`, `\n`, `\r`,
`\\`, or a `\x`, `\u` or `\U` code. -/
def unicodeEscape (n : Nat) : String :=
  if n == '\t'.toNat then "\\t" else if n == '\n'.toNat then "\\n"
  else if n == '\r'.toNat then "\\r" else if n == '\\'.toNat then "\\\\"
  else if n < 0x20 || (0x7f ≤ n && n < 0x100) then "\\x" ++ hex 2 n
  else if n < 0x100 then (Char.ofNat n).toString
  else if n < 0x10000 then "\\u" ++ hex 4 n
  else "\\U" ++ hex 8 n

/-- A string's code points. -/
def codesOf (s : String) : List Nat := s.toList.map Char.toNat

/-- The code points `cs` as text: each code point as its character, and each lone surrogate,
which no `Char` can hold, as its `\u` escape. -/
def codesText (cs : List Nat) : String :=
  cs.foldl (init := "") fun acc n =>
    if n.isValidChar then acc.push (Char.ofNat n) else acc ++ unicodeEscape n

/-- `repr(s)` of a string, from its code points `cs`: in single quotes, or in double quotes if
it has a single quote and no double one; with the quote, backslashes and the code points that
are not printable escaped. -/
def strRepr (cs : List Nat) : String :=
  let q := if cs.contains '\''.toNat && !cs.contains '"'.toNat then '"' else '\''
  let body := cs.foldl (init := "") fun acc n =>
    acc ++ (if n == q.toNat then s!"\\{q}"
      else if n == '\\'.toNat || n == '\t'.toNat || n == '\n'.toNat || n == '\r'.toNat then
        unicodeEscape n
      else if printable n then (Char.ofNat n).toString
      else unicodeEscape n)
  s!"{q}{body}{q}"

/-- `repr(b)` of bytes: `b'…'`, quoted as `strRepr` quotes, with each byte that is no printable
ASCII character as a `\x` code. -/
def bytesRepr (b : ByteArray) : String :=
  let cs := b.toList.map fun x => Char.ofNat x.toNat
  let q := if cs.contains '\'' && !cs.contains '"' then '"' else '\''
  let body := cs.foldl (init := "") fun acc c =>
    let n := c.toNat
    acc ++ (if c == q || c == '\\' then s!"\\{c}"
      else if c == '\t' then "\\t" else if c == '\n' then "\\n" else if c == '\r' then "\\r"
      else if n < 0x20 || 0x7f ≤ n then "\\x" ++ hex 2 n
      else c.toString)
  s!"b{q}{body}{q}"

/-- What `ast.unparse` writes for an infinity: a literal that overflows to one. -/
def infStr : String := "1e309"

/-- A float's `repr`, as the AST carries it (Python's `str` of the value), with `ast.unparse`'s
substitutes for the non-finite values. -/
def floatText (s : String) : String :=
  if s == "inf" then infStr else if s == "-inf" then "-" ++ infStr
  else if s == "nan" then s!"({infStr}-{infStr})" else s

/-- A complex number's `repr`, from the `str`s of its parts: `1j`, or `(1+2j)` with a nonzero
real part.  The imaginary part drops a trailing `.0`, as a complex `repr` does. -/
def complexText (re im : String) : String :=
  let part (s : String) := if s.endsWith ".0" then (s.dropEnd 2).toString else s
  let imj := floatText (part im) ++ "j"
  if re == "0.0" then imj
  else
    let sign := if im.startsWith "-" then "" else "+"
    s!"({floatText (part re)}{sign}{imj})"

/-- A constant, as `ast.unparse` writes it. -/
def constantText (c : constant SourceRange) : String :=
  match c with
  | .ConTrue _ => "True"
  | .ConFalse _ => "False"
  | .ConNone _ => "None"
  | .ConEllipsis _ => "..."
  | .ConPos _ ⟨_, n⟩ => toString n
  | .ConNeg _ ⟨_, n⟩ => s!"-{n}"
  | .ConString _ ⟨_, s⟩ => strRepr (codesOf s)
  | .ConStringCp _ ⟨_, v⟩ => strRepr v.elems.toList
  | .ConFloat _ ⟨_, s⟩ => floatText s
  | .ConComplex _ ⟨_, re⟩ ⟨_, im⟩ => complexText re im
  | .ConBytes _ ⟨_, b⟩ => bytesRepr b

/-! ## f-strings -/

/-- The quotes `ast.unparse` may put around a literal, in its order of preference. -/
def allQuotes : List String := ["'", "\"", "\"\"\"", "'''"]

/-- Whether `q` is one of the triple quotes. -/
def isMulti (q : String) : Bool := q.length == 3

/-- `_str_literal_helper` with `escape_special_whitespace`: the literal `cs`, given by its code
points, escaped, and the quotes of `quotes` it may go between; if it fits none of them, its
`repr` without the outer quotes, and the first quote of `quotes` that contains the quote `repr`
used, or that quote itself if none does. -/
def literalHelper (quotes : List String) (cs : List Nat) : String × List String :=
  let esc := cs.foldl (init := "") fun acc n =>
    acc ++ (if n == '\\'.toNat || !printable n then unicodeEscape n else (Char.ofNat n).toString)
  let qs := if esc.contains '\n' then quotes.filter isMulti else quotes
  let qs := qs.filter fun q => (esc.splitOn q).length.ble 1
  match qs with
  | [] =>
    -- No quote fits: `repr` of the string, between a quote of `quotes` that its first
    -- character belongs to, or that character.
    let r := strRepr cs
    let first := (r.toList.head?).getD '\''
    let q := (quotes.find? (·.contains first)).getD first.toString
    (((r.drop 1).dropEnd 1).toString, [q])
  | _ =>
    match esc.toList.getLast? with
    | none => (esc, qs)
    | some last =>
      let qs := qs.filter (fun q => q.toList.head? != some last) ++
        qs.filter (fun q => q.toList.head? == some last)
      match qs with
      | q :: _ =>
        if q.toList.head? == some last then
          ((esc.dropEnd 1).toString ++ "\\" ++ last.toString, qs)
        else (esc, qs)
      | [] => (esc, qs)

/-- A part of an f-string: a literal part, as its code points, or the text of a replacement
field. -/
inductive FPart where
  | lit (cs : List Nat)
  | field (text : String)

/-- `visit_JoinedStr`'s choice of quotes, given the parts: the parts as written, and the quote;
or `ast.unparse`'s fallback. -/
def joinParts (parts : List FPart) : String :=
  let step (acc : Option (List String × List String)) (part : FPart) :
      Option (List String × List String) :=
    match acc with
    | none => none
    | some (out, qs) =>
      match part with
      | .lit cs =>
        let (v, qs') := literalHelper qs cs
        if qs'.all (!qs.contains ·) then none else some (out ++ [v], qs')
      | .field t =>
        let qs := if t.contains '\n' then qs.filter isMulti else qs
        let qs' := qs.filter fun q => (t.splitOn q).length.ble 1
        some (out ++ [t], if qs'.isEmpty then qs else qs')
  match parts.foldl step (some ([], allQuotes)) with
  | some (out, q :: _) => s!"f{q}{String.join out}{q}"
  | _ =>
    -- The fallback: triple single quotes, and each literal part as `repr` writes it after a
    -- double quote.
    let out := parts.map fun
      | .lit cs =>
        let r := strRepr ('"'.toNat :: cs)
        ((r.drop 2).dropEnd 1).toString
      | .field t => t
    s!"f'''{String.join out}'''"

/-- A literal part of an f-string, from its code points: its braces doubled, and, in a format
specification, its backslashes, quotes and newlines escaped. -/
def fLiteral (spec : Bool) (cs : List Nat) : List Nat :=
  cs.flatMap fun n =>
    if n == '{'.toNat || n == '}'.toNat then [n, n]
    else if spec && (n == '\\'.toNat || n == '\''.toNat || n == '"'.toNat) then ['\\'.toNat, n]
    else if spec && n == '\n'.toNat then ['\\'.toNat, 'n'.toNat]
    else [n]

/-! ## Expressions -/

/-- A binary operator's symbol and precedence. -/
def binop : StrataPython.operator SourceRange → String × Nat
  | .Add _ => ("+", pArith) | .Sub _ => ("-", pArith) | .Mult _ => ("*", pTerm)
  | .MatMult _ => ("@", pTerm) | .Div _ => ("/", pTerm) | .Mod _ => ("%", pTerm)
  | .LShift _ => ("<<", pShift) | .RShift _ => (">>", pShift) | .BitOr _ => ("|", pExpr)
  | .BitXor _ => ("^", pBXor) | .BitAnd _ => ("&", pBAnd) | .FloorDiv _ => ("//", pTerm)
  | .Pow _ => ("**", pPower)

/-- A comparison operator's text. -/
def cmpop : StrataPython.cmpop SourceRange → String
  | .Eq _ => "==" | .NotEq _ => "!=" | .Lt _ => "<" | .LtE _ => "<=" | .Gt _ => ">"
  | .GtE _ => ">=" | .Is _ => "is" | .IsNot _ => "is not" | .In _ => "in"
  | .NotIn _ => "not in"

/-- The code points of `e` if it is a `str` constant, as a literal part of an f-string is. -/
def literalCodes? : expr SourceRange → Option (List Nat)
  | .Constant _ (.ConString _ ⟨_, s⟩) _ => some (codesOf s)
  | .Constant _ (.ConStringCp _ ⟨_, v⟩) _ => some v.elems.toList
  | _ => none

/-- `items_view`: the items, a single one with a trailing comma. -/
def items : List String → String
  | [x] => x ++ ","
  | xs => ", ".intercalate xs

/-- Proves that a recursive call's argument is smaller, for a measure that is a pair. -/
local macro "unparse_decreasing" : tactic => `(tactic| first
  | (apply Prod.Lex.right; omega)
  | (simp only [Prod.lex_def]; omega)
  | (apply Prod.Lex.left
     first
     | omega
     | (simp only [StrataDDM.Ann.mk.sizeOf_spec, Option.some.sizeOf_spec] at *; omega)
     | (have hlt := Array.sizeOf_lt_of_mem ‹_ ∈ _›
        try simp only [keyword.mk_keyword.sizeOf_spec, StrataDDM.Ann.mk.sizeOf_spec,
          comprehension.mk_comprehension.sizeOf_spec, StrataPython.opt_expr.some_expr.sizeOf_spec,
          StrataPython.arg.mk_arg.sizeOf_spec] at hlt
        omega)
     | (have hlt := List.sizeOf_lt_of_mem ‹_ ∈ _›
        omega)))

mutual

/-- The text of `e`, written where the precedence `p` is demanded. -/
def go (pn : Option String) (p : Nat) (e : expr SourceRange) : String :=
  match e with
  | .BoolOp _ op ⟨_, vs⟩ =>
    let (s, q) := match op with
      | .And _ => (" and ", pAnd)
      | .Or _ => (" or ", pOr)
    let parts := vs.attach.toList.mapIdx fun i ⟨v, _⟩ => go pn (min (q + i + 1) pAtom) v
    parensIf (p > q) (s.intercalate parts)
  | .NamedExpr _ t v =>
    parensIf (p > pNamedExpr) s!"{go pn pAtom t} := {go pn pAtom v}"
  | .BinOp _ l op r =>
    let (s, q) := binop op
    let (lp, rp) := if s == "**" then (next q, q) else (q, next q)
    parensIf (p > q) s!"{go pn lp l} {s} {go pn rp r}"
  | .UnaryOp _ op x =>
    match op with
    | .Not _ => parensIf (p > pNot) s!"not {go pn pNot x}"
    | .Invert _ => parensIf (p > pFactor) s!"~{go pn pFactor x}"
    | .UAdd _ => parensIf (p > pFactor) s!"+{go pn pFactor x}"
    | .USub _ => parensIf (p > pFactor) s!"-{go pn pFactor x}"
  | .Lambda _ args body =>
    let a := argsText pn args
    parensIf (p > pTest) s!"lambda{if a.isEmpty then "" else " " ++ a}: {go pn pTest body}"
  | .IfExp _ test body orelse =>
    parensIf (p > pTest)
      s!"{go pn (next pTest) body} if {go pn (next pTest) test} else {go pn pTest orelse}"
  | .Dict _ ⟨_, ks⟩ ⟨_, vs⟩ =>
    let keys := ks.attach.toList.map fun ⟨k, _⟩ => keyText pn k
    let items := (keys.zip vs.attach.toList).map fun (k, ⟨v, _⟩) =>
      match k with
      | none => "**" ++ go pn pExpr v
      | some k => s!"{k}: {go pn pTest v}"
    "{" ++ ", ".intercalate items ++ "}"
  | .Set _ ⟨_, es⟩ =>
    if es.isEmpty then "{*()}"
    else "{" ++ ", ".intercalate (es.attach.toList.map fun ⟨x, _⟩ => go pn pTest x) ++ "}"
  | .ListComp _ elt ⟨_, gens⟩ => "[" ++ go pn pTest elt ++ comps pn gens ++ "]"
  | .SetComp _ elt ⟨_, gens⟩ => "{" ++ go pn pTest elt ++ comps pn gens ++ "}"
  | .GeneratorExp _ elt ⟨_, gens⟩ => "(" ++ go pn pTest elt ++ comps pn gens ++ ")"
  | .DictComp _ k v ⟨_, gens⟩ =>
    "{" ++ go pn pTest k ++ ": " ++ go pn pTest v ++ comps pn gens ++ "}"
  | .Await _ v => parensIf (p > pAwait) s!"await {go pn pAtom v}"
  | .Yield _ ⟨_, v⟩ =>
    match v with
    | some v => parensIf (p > pYield) s!"yield {go pn pAtom v}"
    | none => parensIf (p > pYield) "yield"
  | .YieldFrom _ v => parensIf (p > pYield) s!"yield from {go pn pAtom v}"
  | .Compare _ l ⟨_, ops⟩ ⟨_, cs⟩ =>
    let rest := (ops.toList.zip cs.attach.toList).map fun (o, ⟨c, _⟩) =>
      s!" {cmpop o} {go pn (next pCmp) c}"
    parensIf (p > pCmp) (go pn (next pCmp) l ++ String.join rest)
  | .Call _ f ⟨_, args⟩ ⟨_, kws⟩ =>
    let as := args.attach.toList.map fun ⟨a, _⟩ => go pn pTest a
    let ks := kws.attach.toList.map fun ⟨k, _⟩ => keywordText pn k
    go pn pAtom f ++ "(" ++ ", ".intercalate (as ++ ks) ++ ")"
  | .JoinedStr _ ⟨_, vs⟩ =>
    joinParts (vs.attach.toList.map fun ⟨v, _⟩ =>
      match literalCodes? v with
      | some cs => .lit (fLiteral false cs)
      | none => .field (fInner pn false v))
  | .FormattedValue _ v conv fmt => joinParts [.field (fvText pn v conv fmt)]
  | .Interpolation .. | .TemplateStr .. => "<t-string>"
  | .Constant _ c ⟨_, kind⟩ =>
    (if kind.map (·.val) == some "u" then "u" else "") ++ constantText c
  | .Attribute _ v ⟨_, a⟩ _ =>
    let sp := match v with
      | .Constant _ (.ConPos ..) _ | .Constant _ (.ConNeg ..) _ | .Constant _ (.ConTrue _) _
      | .Constant _ (.ConFalse _) _ => " "
      | _ => ""
    s!"{go pn pAtom v}{sp}.{mangle pn a}"
  | .Subscript _ v (.Tuple _ ⟨_, es⟩ _) _ =>
    let inner := if es.isEmpty then "()" else items (es.attach.toList.map fun ⟨x, _⟩ => go pn pTest x)
    go pn pAtom v ++ "[" ++ inner ++ "]"
  | .Subscript _ v s _ => go pn pAtom v ++ "[" ++ go pn pTest s ++ "]"
  | .Starred _ v _ => "*" ++ go pn pExpr v
  | .Name _ ⟨_, n⟩ _ => mangle pn n
  | .List _ ⟨_, es⟩ _ => "[" ++ ", ".intercalate (es.attach.toList.map fun ⟨x, _⟩ => go pn pTest x) ++ "]"
  | .Tuple _ ⟨_, es⟩ _ =>
    parensIf (es.isEmpty || p > pTuple) (items (es.attach.toList.map fun ⟨x, _⟩ => go pn pTest x))
  | .Slice _ ⟨_, lo⟩ ⟨_, hi⟩ ⟨_, st⟩ =>
    let lo := match lo with | some x => go pn pTest x | none => ""
    let hi := match hi with | some x => go pn pTest x | none => ""
    let st := match st with | some x => ":" ++ go pn pTest x | none => ""
    s!"{lo}:{hi}{st}"
termination_by (sizeOf e, 1)
decreasing_by all_goals (simp_wf; unparse_decreasing)

/-- A dictionary key's text, or `none` for a `**` entry. -/
def keyText (pn : Option String) (k : StrataPython.opt_expr SourceRange) : Option String :=
  match k with
  | .some_expr _ k => some (go pn pTest k)
  | .missing_expr _ => none
termination_by (sizeOf k, 2)
decreasing_by all_goals (simp_wf; unparse_decreasing)

/-- A part of an f-string, or of its format specification if `spec`. -/
def fInner (pn : Option String) (spec : Bool) (e : expr SourceRange) : String :=
  match e with
  | .JoinedStr _ ⟨_, vs⟩ => String.join (vs.attach.toList.map fun ⟨v, _⟩ => fInner pn spec v)
  | .Constant _ (.ConString _ ⟨_, s⟩) _ => codesText (fLiteral spec (codesOf s))
  | .Constant _ (.ConStringCp _ ⟨_, v⟩) _ => codesText (fLiteral spec v.elems.toList)
  | .FormattedValue _ v conv fmt => fvText pn v conv fmt
  | e => go pn pTest e
termination_by (sizeOf e, 2)
decreasing_by all_goals (simp_wf; unparse_decreasing)

/-- A replacement field of an f-string, `{v!c:spec}`, from its value, its conversion and its
format specification. -/
def fvText (pn : Option String) (v : expr SourceRange) (conv : StrataPython.int SourceRange)
    (fmt : StrataDDM.Ann (Option (expr SourceRange)) SourceRange) : String :=
  let x := go pn (next pTest) v
  let x := if x.startsWith "{" then " " ++ x else x
  let c := match conv with
    | .IntPos _ ⟨_, n⟩ => s!"!{Char.ofNat n}"
    | .IntNeg _ _ => ""
  let f := match fmt with
    | ⟨_, some f⟩ => ":" ++ fInner pn true f
    | ⟨_, none⟩ => ""
  "{" ++ x ++ c ++ f ++ "}"
termination_by (sizeOf v + sizeOf conv + sizeOf fmt, 3)
decreasing_by all_goals (simp_wf; unparse_decreasing)

/-- A keyword argument: `k=v`, or `**v`.  Its name is not mangled. -/
def keywordText (pn : Option String) (k : keyword SourceRange) : String :=
  match k with
  | .mk_keyword _ ⟨_, n⟩ v =>
    match n with
    | some n => s!"{n.val}={go pn pTest v}"
    | none => "**" ++ go pn pTest v
termination_by (sizeOf k, 2)
decreasing_by all_goals (simp_wf; unparse_decreasing)

/-- The generators of a comprehension, each ` for t in it if c`. -/
def comps (pn : Option String) (gs : Array (comprehension SourceRange)) : String :=
  String.join (gs.attach.toList.map fun ⟨g, _⟩ => compText pn g)
termination_by (sizeOf gs, 3)
decreasing_by all_goals (simp_wf; unparse_decreasing)

/-- One generator of a comprehension, ` for t in it if c`. -/
def compText (pn : Option String) (g : comprehension SourceRange) : String :=
  match g with
  | .mk_comprehension _ t it ⟨_, ifs⟩ isAsync =>
    let a := match isAsync with
      | .IntPos _ ⟨_, n⟩ => n != 0
      | .IntNeg _ _ => true
    let cs := String.join (ifs.attach.toList.map fun ⟨c, _⟩ => " if " ++ go pn (next pTest) c)
    s!"{if a then " async for " else " for "}{go pn pTuple t} in {go pn (next pTest) it}{cs}"
termination_by (sizeOf g, 2)
decreasing_by all_goals (simp_wf; unparse_decreasing)

/-- A lambda's parameters, as `visit_arguments` writes them. -/
def argsText (pn : Option String) (a : arguments SourceRange) : String :=
  match a with
  | .mk_arguments _ ⟨_, posonly⟩ ⟨_, args⟩ ⟨_, vararg⟩ ⟨_, kwonly⟩ ⟨_, kwDefaults⟩ ⟨_, kwarg⟩
      ⟨_, defaults⟩ =>
    let all := posonly.toList ++ args.toList
    let nd := all.length - defaults.size
    let argName (x : arg SourceRange) : String :=
      match x with
      | .mk_arg _ ⟨_, n⟩ _ _ => mangle pn n
    let ds := defaults.attach.toList.map fun ⟨d, _⟩ => go pn pTest d
    let pos := all.mapIdx fun i x =>
      let d := if i < nd then "" else "=" ++ (ds[i - nd]?.getD "")
      argName x ++ d ++ (if i + 1 == posonly.size then ", /" else "")
    let star := match vararg with
      | some v => some ("*" ++ argName v)
      | none => if kwonly.isEmpty then none else some "*"
    let kwds := kwDefaults.attach.toList.map fun ⟨d, _⟩ =>
      match d with
      | .some_expr _ x => some (go pn pTest x)
      | .missing_expr _ => none
    let kws := kwonly.toList.mapIdx fun i x =>
      argName x ++ (match kwds[i]? with | some (some d) => "=" ++ d | _ => "")
    let kw := match kwarg with
      | some k => some ("**" ++ argName k)
      | none => none
    ", ".intercalate (pos ++ star.toList ++ kws ++ kw.toList)
termination_by (sizeOf a, 2)
decreasing_by all_goals (simp_wf; unparse_decreasing)

end

/-- The text of the expression `e`, as `ast.unparse` writes it, its private names mangled for
the class `pn`. -/
def text (pn : Option String) (e : expr SourceRange) : String := go pn pTest e

end

end StrataPython.Dyn.Unparse
