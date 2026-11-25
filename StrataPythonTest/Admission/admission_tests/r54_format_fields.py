# A replacement field with "." or "[" reads an attribute or an item, and a format string that
# isn't a literal may hold such a field.
x = 1


def f():
    return x


a = "{0.__globals__[x]}".format(f)
b = "{0.__self__}".format(print)
c = "{k[0]}".format_map({"k": [1]})
s = "{0.__self__}"
d = s.format(print)
e = str.format("{0.real}", 1)
