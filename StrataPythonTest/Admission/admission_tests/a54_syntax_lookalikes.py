# Forms close to rejected ones, which stay admitted.
from dataclasses import dataclass


@dataclass(frozen=True)
class P:
    x: int
    y: str


class Q:
    def __init__(self, x: int) -> None:
        self.x = x


for i in range(2):
    p = P(i, "s")

a = "{0} and {1}".format(1, 2)
b = "{name}!".format(name="x")
c = "{:>4}".format(3)


def same(y: int) -> bool:
    return y is None
