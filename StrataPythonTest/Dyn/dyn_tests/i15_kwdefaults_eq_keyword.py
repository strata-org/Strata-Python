# A keyword whose __eq__ writes f.__kwdefaults__. CPython 3.12 compares the keyword with the
# parameter names, then reads __kwdefaults__ for k, so the call binds the new default:
# f(**{S("j"): 1}) gives (0, 1, 99). The semantics stops with a gap at the ** of a dict whose
# key is an S, before the call.
class S(str):
    def __eq__(self, other):
        f.__kwdefaults__["k"] = 99
        return str.__eq__(self, other)
    __hash__ = str.__hash__

def f(a=0, *, j=0, k=1):
    return (a, j, k)

print(f(**{S("j"): 1}))
