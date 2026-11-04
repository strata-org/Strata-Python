# Identity that CPython leaves undefined, and hashes that disagree with equality.
from dataclasses import dataclass, field

a = 257
print(a is 257, a is (1, 2), id(a))


@dataclass(unsafe_hash=True)
class P:
    x: int = field(hash=True, compare=False)
