# Operations on fresh instances of model classes whose models don't define the special method
# that CPython looks up first, or whose MRO CPython can't compute. x in s needs __hash__ when s
# may be a set or a dict, t[k] += v reads t[k] first, and str(x, encoding) decodes x. A dict's
# d |= x never calls x.__ror__: it iterates x, or reads x.keys and x[k].
import lib

n = len(lib.E())
t = bool(lib.L())
s = lib.E() + 1
h = {lib.Q(): 1}
v = len(lib.V())
for x in lib.E():
    pass
with lib.E():
    pass
f = f"{lib.E()}"
r = str(lib.E())
p = "%s" % lib.E()
u = "a"
u %= lib.E()
i = iter(lib.E(), 0)
z = {*lib.E()}
w = len(lib.Z())
in_set = lib.Q() in {1, 2}
d = {1: 2}
in_dict = lib.Q() in d
lib.S()[0] += 1
decoded = str(lib.E(), "utf-8")
d2 = {}
d2 |= lib.R()
