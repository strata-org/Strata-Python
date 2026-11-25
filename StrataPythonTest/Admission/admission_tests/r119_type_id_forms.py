# type and id used other than in the comparisons that admit them.
class C:
    pass


def meta(x: C) -> object:
    return type(x)


c = C()
print(type(c))
K = type(C)("K", (), {})
t = type
print(sorted([1], key=id))
print(0 < type(c) == C)
print(c == id(c), f"{id(c)}", print(1, sep=id(c)))
print((k := id(c)) == id(c), (u := type(c)) == C)
