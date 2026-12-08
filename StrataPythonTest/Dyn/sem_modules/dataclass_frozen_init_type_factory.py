from dataclasses import dataclass, field

def fac():
    print("factory runs")
    return []

@dataclass(frozen=True)
class E:
    b: list = field(default_factory=fac, init=False)

@dataclass(frozen=True)
class F:
    a: int
    b: list = field(default_factory=fac)

class K:
    pass

try:
    E.__init__(K)
except TypeError as e:
    print("E TypeError", e)
try:
    F.__init__(K, 1)
except TypeError as e:
    print("F TypeError", e)
print(getattr(K, "a", "none"), getattr(K, "b", "none"))
