# PyLate v0 doesn't model typing.Sequence, which the model of typing declares.
import typing
from typing import Sequence


def f(xs: Sequence) -> int:
    return len(xs)


def g(xs: typing.Sequence) -> int:
    return len(xs)
