# Tuple[()] and tuple[()] both stand for the type of the empty tuple, which the rules don't model
# yet, so both are rejected as not yet.
from typing import Tuple


def f(x: Tuple[()]) -> int:
    return 0


def g(x: tuple[()]) -> int:
    return 0
