# The element types of the values that PySpec models give count as closed by the trusted assumption
# about element types: the elements of a List[int], the values of a dict[str, int], and the
# declared values of a TypedDict, also of a field, by isinstance, with the IR return test's
# promotions, e.g. an element of a List[float] may be an int. The pass decides this once, at the
# call that gives the value. A part that the program wrote keeps the type that the program gave
# it, and needs no trust: it is a value that the program already held. Every later read of what
# the value holds, also after a write through an alias, falls to the analysis-based rule
# model-special-methods, which the verdict lists as unchecked. So does every operation that may
# see a key that a TypedDict doesn't declare, and a value that the program may have written
# before a parameter that a model class annotates gets it, or before a field read from a caught
# model exception.
import lib

x1 = lib.f_list()[0]
x2 = lib.f_dict()["a"]
x3 = lib.f_nested()[0][0]
x4 = lib.f_models()[0].n()
for x5 in lib.f_list():
    print(x5 + 1)

c = lib.C()
x6 = c.xs[0]
x7 = c.m()["k"]
x8 = c.td["a"]


def h(p: lib.C) -> int:
    return p.items()[0]


def returns_c() -> lib.C: ...


# After a write through an alias, c.xs[0] may be a str.
ys = c.xs
ys.append("s")
x9 = c.xs[0]
x10 = h(c)

# A part that the program wrote reaches a later return: get_xs may give back c.xs with its "s".
c.xs.append("s")
y1 = c.get_xs()[0]
zs = [1]
c.set_xs(zs)
zs.append("s")
y2 = c.get_xs()[1]

# An element of a List[float] may be an int, by the return test's promotions. A float and an int
# both have real, which the list holds for both, so this read is admitted.
y3 = lib.f_out()["Xs"][0].real

# An element of a List[Literal["ACTIVE", "INACTIVE"]] may be any str, e.g. an enum value that the
# model doesn't list, so this subscript may raise KeyError.
y4 = {"ACTIVE": 1, "INACTIVE": 0}[lib.states()[1]]

# Every value of a dict[str, list[int]] is a list, by the trust, although the IR's return test
# checks only the dict. A library that returns {"k": (1,)} breaks the trust, and append raises
# AttributeError.
lib.f_dict_of_lists()["k"].append(2)

# Operations on a TypedDict that may see a key that it doesn't declare.
r = lib.f_td()
name = r["Name"]
for k in r:
    print(k)
vs = list(r.values())
its = r.items()
size = len(r)
has = "Other" in r
other = r["Other"]

try:
    lib.f_list()
except lib.E as e:
    e.codes.append("s")
    first = e.codes[0]
