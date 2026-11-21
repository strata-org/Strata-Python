# The AST export writes a str constant holding a lone surrogate code point, U+D800 to U+DFFF, as its
# exact code points, which the semantics' strings (Lean strings) cannot hold. So the pass rejects it
# (unmodelled-syntax): here len(s) is 1 in CPython 3.12.
s = "\ud800"
print(len(s))
