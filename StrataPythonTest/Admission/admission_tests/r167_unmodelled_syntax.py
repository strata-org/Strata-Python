# The syntax classifiers reject what no rule admits yet: except*, the !a conversion, a format spec
# with a nested replacement field, a literal % format with a %(name) field or a %a field, and * in
# a subscript's index. The rules reject the !a conversion and a nested field in the literal format
# string of str.format and str.format_map too.
x = 3
w = 5
d = {(1, 2): 3}
i = [1, 2]
try:
    x = 1
except* ValueError:
    x = 2
print(f"{x!a}", f"{x:>{w}}", "%(a)s" % {"a": 1}, d[*i])
print("%a" % (x,), "%s and %-5a" % (x, w))
print("{!a}".format(x), "{:{}}".format(x, w), "{x:{w}}".format_map({"x": x, "w": w}))
print(str.format("{0!a}", x), str.format_map("{a:>{b}}", {"a": x, "b": w}), "{!r:>5}".format(x))
