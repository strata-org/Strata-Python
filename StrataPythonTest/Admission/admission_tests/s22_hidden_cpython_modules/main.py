# A program module whose name is one of CPython's own modules hides it: CPython 3.12 runs the
# real abc (already loaded at start-up), so abc.f() raises AttributeError, and dataclasses
# imports this keyword instead of its own, which raises ImportError. The frozen module __hello__
# hides the program's __hello__, so __hello__.x raises AttributeError.
from dataclasses import dataclass
import abc
import __hello__


@dataclass(frozen=True)
class P:
    a: int


x = abc.f()
y = __hello__.x
