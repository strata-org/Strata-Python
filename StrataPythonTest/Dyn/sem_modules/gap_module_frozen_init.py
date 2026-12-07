# A frozen dataclass's __init__ applied to a module: it writes the field a with object.__setattr__.
import dataclasses
from dataclasses import dataclass


@dataclass(frozen=True)
class C:
    a: int


print("before")
C.__init__(dataclasses, 5)
print(dataclasses.a)
