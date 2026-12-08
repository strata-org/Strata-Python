# A frozen dataclass's __init__ applied to a class whose metaclass is M: CPython's
# object.__setattr__ raises TypeError, which names the metaclass.
from dataclasses import dataclass
@dataclass(frozen=True)
class C:
    a: int
class M(type):
    pass
class K(metaclass=M):
    pass
try:
    C.__init__(K, 5)
except TypeError as e:
    print("TypeError", e)
print(getattr(K, "a", "none"))
