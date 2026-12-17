/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Unparse
-- The unparser runs as compiled code below.
meta import StrataPython.Dyn.Unparse

set_option autoImplicit false

/-!
# Expressions as text

`Unparse.text` on expressions written by hand, against what CPython 3.12's `ast.unparse`
gives for them, with private names mangled.  `StrataPythonTestExtra/DynTranslateTest.lean`
compares it with CPython itself on every annotation of the corpus.
-/

namespace StrataPython.Dyn.UnparseTest

open StrataPython.Dyn.Unparse
open StrataPython (expr)
open StrataDDM (SourceRange)

private def r : SourceRange := .none
private def nm (s : String) : expr SourceRange := .Name r ⟨r, s⟩ (.Load r)
private def int (n : Nat) : expr SourceRange := .Constant r (.ConPos r ⟨r, n⟩) ⟨r, none⟩
private def str (s : String) : expr SourceRange := .Constant r (.ConString r ⟨r, s⟩) ⟨r, none⟩
/-- A `str` constant by its code points, as the AST gives one with a lone surrogate. -/
private def strCp (cs : Array Nat) : expr SourceRange :=
  .Constant r (.ConStringCp r ⟨r, ⟨.cp, cs⟩⟩) ⟨r, none⟩
/-- A replacement field `{v}` or `{v:spec}`, without a conversion. -/
private def fv (v : expr SourceRange) (spec : Option (expr SourceRange)) : expr SourceRange :=
  .FormattedValue r v (.IntNeg r ⟨r, 1⟩) ⟨r, spec⟩
private def fstr (vs : Array (expr SourceRange)) : expr SourceRange := .JoinedStr r ⟨r, vs⟩
private def bin (a : expr SourceRange) (op : StrataPython.operator SourceRange)
    (b : expr SourceRange) : expr SourceRange := .BinOp r a op b
private def neg (a : expr SourceRange) : expr SourceRange := .UnaryOp r (.USub r) a
private def sub (v s : expr SourceRange) : expr SourceRange := .Subscript r v s (.Load r)
private def tup (es : Array (expr SourceRange)) : expr SourceRange := .Tuple r ⟨r, es⟩ (.Load r)
private def attr (v : expr SourceRange) (a : String) : expr SourceRange :=
  .Attribute r v ⟨r, a⟩ (.Load r)
private def t (e : expr SourceRange) : String := text none e

-- Names, and private names mangled for the class: `_C` strips its underscores, a dunder stays.
#guard t (nm "x") == "x"
#guard text (some "C") (nm "__T") == "_C__T"
#guard text (some "_C") (nm "__T") == "_C__T"
#guard text (some "C") (nm "__x__") == "__x__"
#guard text (some "C") (sub (nm "__T") (attr (nm "a") "__b")) == "_C__T[a._C__b]"

-- Precedence: `**` is right-associative, `-` left-associative, and a unary minus binds less
-- than `**`.
#guard t (bin (neg (int 1)) (.Pow r) (int 2)) == "(-1) ** 2"
#guard t (bin (int 1) (.Pow r) (bin (int 2) (.Pow r) (int 3))) == "1 ** 2 ** 3"
#guard t (bin (bin (int 1) (.Sub r) (int 2)) (.Sub r) (int 3)) == "1 - 2 - 3"
#guard t (bin (int 1) (.Sub r) (bin (int 2) (.Sub r) (int 3))) == "1 - (2 - 3)"
#guard t (sub (bin (nm "A") (.BitOr r) (nm "B")) (nm "int")) == "(A | B)[int]"
#guard t (bin (int 10) (.Pow r) (int 20)) == "10 ** 20"

-- Tuples: in a subscript without parentheses, an empty one `()`, a single one `(1,)`.
#guard t (sub (nm "dict") (tup #[nm "str", nm "int"])) == "dict[str, int]"
#guard t (sub (nm "tuple") (tup #[])) == "tuple[()]"
#guard t (tup #[int 1]) == "(1,)"

-- An attribute of an integer literal gets a space, and so does one of `True`, an `int` too.
#guard t (attr (int 3) "real") == "3 .real"
#guard t (attr (.Constant r (.ConTrue r) ⟨r, none⟩) "real") == "True .real"

-- Displays: an empty set, a dict with `**`.
#guard t (.Set r ⟨r, #[]⟩) == "{*()}"
#guard t (.Dict r ⟨r, #[.missing_expr r, .some_expr r (str "a")]⟩ ⟨r, #[nm "d", int 1]⟩) ==
  "{**d, 'a': 1}"

-- A dict nested 40 deep, with a `**` entry at every second level. Each entry's value is written
-- once, so the time grows linearly with the depth.
private def nest : Nat → expr SourceRange
  | 0 => nm "d"
  | n + 1 =>
    .Dict r ⟨r, #[if n % 2 == 0 then .some_expr r (int 1) else .missing_expr r]⟩ ⟨r, #[nest n]⟩
#guard t (nest 3) == "{1: {**{1: d}}}"
#guard t (nest 40) == (List.range 20).foldl (fun s _ => "{**{1: " ++ s ++ "}}") "d"

-- Lambdas with every kind of parameter, comprehensions, `await` and `yield`, which a corpus
-- annotation can't hold without making a scope or a generator.
private def arg (n : String) : StrataPython.arg SourceRange := .mk_arg r ⟨r, n⟩ ⟨r, none⟩ ⟨r, none⟩
#guard t (.Lambda r (.mk_arguments r ⟨r, #[arg "x"]⟩ ⟨r, #[arg "y"]⟩ ⟨r, some (arg "a")⟩
  ⟨r, #[arg "z", arg "k"]⟩ ⟨r, #[.missing_expr r, .some_expr r (int 2)]⟩ ⟨r, some (arg "kw")⟩
  ⟨r, #[int 1]⟩) (nm "x")) == "lambda x, /, y=1, *a, z, k=2, **kw: x"
#guard t (.Lambda r (.mk_arguments r ⟨r, #[]⟩ ⟨r, #[]⟩ ⟨r, none⟩ ⟨r, #[arg "k"]⟩
  ⟨r, #[.missing_expr r]⟩ ⟨r, none⟩ ⟨r, #[]⟩) (nm "k")) == "lambda *, k: k"
#guard text (some "C") (.Lambda r (.mk_arguments r ⟨r, #[]⟩ ⟨r, #[arg "__p"]⟩ ⟨r, none⟩ ⟨r, #[]⟩
  ⟨r, #[]⟩ ⟨r, none⟩ ⟨r, #[]⟩) (nm "__p")) == "lambda _C__p: _C__p"
private def comp (tgt it : expr SourceRange) (ifs : Array (expr SourceRange)) (async : Nat) :
    StrataPython.comprehension SourceRange :=
  .mk_comprehension r tgt it ⟨r, ifs⟩ (.IntPos r ⟨r, async⟩)
#guard t (.ListComp r (nm "x") ⟨r, #[comp (nm "x") (nm "y") #[nm "c", nm "d"] 0]⟩) ==
  "[x for x in y if c if d]"
#guard t (.ListComp r (nm "x") ⟨r, #[comp (nm "x") (nm "y") #[] 1]⟩) == "[x async for x in y]"
#guard t (.GeneratorExp r (nm "x") ⟨r, #[comp (tup #[nm "a", nm "b"]) (nm "y") #[] 0]⟩) ==
  "(x for a, b in y)"
#guard t (.DictComp r (nm "k") (nm "v") ⟨r, #[comp (nm "k") (nm "z") #[] 0]⟩) ==
  "{k: v for k in z}"
#guard t (.SetComp r (nm "x") ⟨r, #[comp (nm "x") (nm "y") #[] 0]⟩) == "{x for x in y}"
#guard t (.Await r (bin (nm "a") (.Add r) (nm "b"))) == "await (a + b)"
#guard t (.Yield r ⟨r, none⟩) == "(yield)"
#guard t (.YieldFrom r (nm "x")) == "(yield from x)"

-- A lambda without parameters, and a conditional expression.
#guard t (.Lambda r (.mk_arguments r ⟨r, #[]⟩ ⟨r, #[]⟩ ⟨r, none⟩ ⟨r, #[]⟩ ⟨r, #[]⟩ ⟨r, none⟩
  ⟨r, #[]⟩) (int 1)) == "lambda: 1"
#guard t (.IfExp r (nm "c") (int 1) (int 2)) == "1 if c else 2"

-- An f-string with a literal part and a replacement field.
#guard t (.JoinedStr r ⟨r, #[str "a", .FormattedValue r (nm "x") (.IntNeg r ⟨r, 1⟩) ⟨r, none⟩]⟩) ==
  "f'a{x}'"

-- Literals: the quotes `repr` picks, escapes, bytes, floats and complex numbers.
private def sr (s : String) : String := strRepr (codesOf s)
#guard sr "it's" == "\"it's\""
-- A known difference from `ast.unparse`, pinned: an unassigned code point is kept, where
-- CPython escapes it ('\u0378').
#guard sr "\u0378" == "'\u0378'"
#guard sr "\\ud800" == "'\\\\ud800'"
#guard sr "a\"b\n" == "'a\"b\\n'"
#guard sr "a'b\"" == "'a\\'b\"'"
#guard sr "\u00a0x" == "'\\xa0x'"
#guard sr "\u0890" == "'\\u0890'" && sr "\u2028" == "'\\u2028'"
#guard bytesRepr ⟨#[97, 98, 0]⟩ == "b'ab\\x00'"
#guard floatText "1e+16" == "1e+16" && floatText "inf" == "1e309"
#guard complexText "0.0" "1.0" == "1j" && complexText "0.0" "2.5" == "2.5j"

-- Lone surrogates, which come as code points: `repr` escapes them, also in an f-string's literal
-- part, in `repr`'s text for a literal part that no remaining quote fits, and in the fallback for
-- a whole f-string that no quote fits.
#guard t (strCp #[0xd800, 0x10ffff, 0xdbff, 0xdc00]) == "'\\ud800\\U0010ffff\\udbff\\udc00'"
#guard t (strCp #[0x69, 0x74, 0x27, 0x73, 0xd800]) == "\"it's\\ud800\""
#guard t (fstr #[strCp #[0x61, 0xdc80], fv (nm "c") none]) == "f'a\\udc80{c}'"
#guard t (fstr #[str "'\"", fv (nm "c") none, strCp #[0x27, 0x27, 0x27, 0x22, 0x22, 0x22, 0xdfff]])
  == "f''''\"{c}\\'\\'\\'\"\"\"\\udfff'''"
#guard t (fstr #[str "'''\"", fv (nm "c") none, strCp #[0x22, 0x22, 0x22, 0xd800]]) ==
  "f'''\\'\\'\\'\"{c}\"\"\"\\ud800'''"
-- The other known difference: `ast.unparse` writes a lone surrogate of a format specification as
-- it is, which a `String` can't hold, so the text has its escape instead.
#guard t (fstr #[fv (nm "c") (some (fstr #[str "a", fv (nm "w") none, strCp #[0xd800]]))]) ==
  "f'{c:a{w}\\ud800}'"

end StrataPython.Dyn.UnparseTest
