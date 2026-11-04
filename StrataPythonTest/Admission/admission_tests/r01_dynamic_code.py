# Code or a namespace used at run time, in many nested positions; the rule goes by the name, so
# a function of the program's own called eval is rejected too.
src = "1 + 1"
eval(src)
exec(src)
f = lambda x=compile: x
g = globals()
h = locals()
v = vars()
breakpoint()


class C:
    ys = [locals for _ in range(1)]

    def m(self, k=globals):
        return f"{eval}"


def eval(x):
    return x


T = type("T", (), {})
