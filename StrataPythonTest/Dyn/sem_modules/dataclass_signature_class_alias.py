from dataclasses import dataclass

class A:
    pass

@dataclass
class D:
    cls: A
    alias: list[int]
    union: int | str

print(D.__doc__)
