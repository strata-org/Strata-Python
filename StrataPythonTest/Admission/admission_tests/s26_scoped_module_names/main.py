# A name that an import binds is a module only where that binding is the one the read sees. In
# CPython 3.12, the parameter a of g is a string, so a.format_map runs a format string; so does
# the module-level a after its rebinding. An import inside a function is a module there.
import a


def g(a):
    return a.format_map({"k": 1})


def h():
    import a
    return a.g()


print(g("{k.__class__}"))
print(h())
a = "{k.__class__}"
print(a.format_map({"k": 1}))
