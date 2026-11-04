# A spec of typing (r224_typing_spec.specs) changes no member of typing that the pass admits:
# Sequence stays rejected, imported and read as an attribute, and Optional stays admitted.
import typing
from typing import Optional, Sequence


def f(xs: Sequence) -> int:
    return len(xs)


def g(xs: typing.Sequence, n: Optional[int]) -> int:
    return len(xs)
