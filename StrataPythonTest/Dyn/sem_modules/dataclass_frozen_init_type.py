# A frozen dataclass's __init__ applied to a class: CPython's object.__setattr__ raises TypeError
# before the write.
from dataclasses import dataclass
@dataclass(frozen=True)
class C:
    a: int
class K:
    pass
print("before")
try:
    C.__init__(K, 5)
except TypeError as e:
    print("TypeError", e)
print(getattr(K, "a", "none"))
