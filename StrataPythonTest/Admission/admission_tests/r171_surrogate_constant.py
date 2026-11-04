# The AST export spells a lone surrogate code point, U+D800 to U+DFFF, as the six characters \ud800,
# the same as a backslash followed by ud800. So the pass rejects every str constant that holds such
# a sequence (unmodelled-syntax): here len(s) is 1 in CPython 3.12.
s = "\ud800"
print(len(s))
