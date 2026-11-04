# The syntax classifiers reject what no rule admits yet: except*, the !a conversion, a format spec
# with a nested replacement field, a literal % format with a %(name) field or a %a field, and * in
# a subscript's index.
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
