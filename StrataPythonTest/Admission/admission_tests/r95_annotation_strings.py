# String annotations, read as the names they spell, in signatures, class bodies, function bodies
# and at the module level: names that nothing binds, a typing member that doesn't exist, typing
# members that aren't types, a module, a nested class, and a string under a subscript whose name
# only looks like Literal.
import typing
from typing import List as Literal
from typing import Optional, TypedDict


def f(a: Optional["Missing"], b: "Missing", c: Literal["Missing"]) -> None:
    x: "typing.Missing" = 0
    y: "typing" = 0
    z: "typing.cast" = 0
    t: "TypedDict" = {}
    print(x, y, z, t)


class Box:
    item: "Absent"


class Outer:
    class Inner:
        pass

    def m(self) -> None:
        y: "Outer.Inner" = Outer.Inner()
        print(y)


y: "NeverBound" = 0
