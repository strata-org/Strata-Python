# Annotations whose names don't stand for types: a constant's alias, builtin functions, a
# function, an instance, a module, an attribute of an instance (which runs a property's getter),
# a Literal argument other than a constant, Annotated metadata that may run code, aliases of
# such annotations, and bare special forms.
import typing
from typing import Annotated, Literal, Optional


class K:
    @property
    def attr(self) -> int:
        return 1


k = K()
X = 5
MAX = 3
table = {"a": 1}
LiteralAlias = Literal[MAX]
MetadataAlias = Annotated[int, k.attr]


def g() -> None:
    pass


def values(a: X, b: print, c: len, d: g, e: k, f: typing, h: abs) -> None:
    pass


def attributes(a: k.attr, b: Annotated[int, k.attr], c: Literal[k.attr], d: Literal[MAX]) -> None:
    x: k.attr = 0
    print(x)


def metadata(a: Annotated[int, table["a"]], b: Annotated[int, MAX | MAX]) -> None:
    pass


def aliases() -> None:
    x: LiteralAlias = 3
    y: MetadataAlias = 1
    print(x, y)


def bare(a: Optional, b: Annotated) -> None:
    x: Optional = None
    print(x)
