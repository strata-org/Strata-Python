# dict.fromkeys and str.upper are attributes of builtin classes, but dict.bogus and
# list.frobnicate aren't: CPython raises AttributeError on them, so the module's analysis-based
# rules are unchecked.
a = dict.fromkeys([1])
b = "a".upper()
x = dict.bogus
y = [1].frobnicate()
print(a, b, x, y)
