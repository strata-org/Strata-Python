# An except type must name an exception class when its clause is tested. A name must be bound
# once, before the clause, by a statement that isn't under a compound statement, and nothing may
# store it through global or nonlocal (POMAD §5.2). A class decorator other than dataclass may
# replace the class. A spec member is a class only if the spec declares it with an exception base
# (r28_except_bindings.specs).
import json
import a
from a import Spoiled

c = len([]) > 0
if c:
    Maybe = ValueError
try:
    pass
except Later:
    pass
Later = KeyError
Stored = ValueError


def store() -> None:
    global Stored
    Stored = 5


class K:
    global InClass
    InClass = 5


InClass = ValueError


def rebind() -> None:
    global IndexError
    IndexError = 5


def local() -> None:
    if c:
        class L(Exception):
            pass
    try:
        pass
    except L:
        pass
    try:
        pass
    except M:
        pass

    class M(Exception):
        pass

    class N(Exception):
        pass

    def spoil() -> None:
        nonlocal N
        N = 5
    try:
        pass
    except N:
        pass


try:
    json.loads("{")
except Maybe:
    pass
except Stored:
    pass
except InClass:
    pass
except IndexError:
    pass
except Spoiled:
    pass
except a.Cond:
    pass
except json.JSONDecodeError:
    pass


import typing
import csv

try:
    pass
except typing.Any:
    pass
except csv.Error:
    pass


def to_int(c: object) -> int:
    return 5


@to_int
class Replaced(Exception):
    pass


def local_replaced() -> None:
    @to_int
    class R(Exception):
        pass
    try:
        pass
    except R:
        pass


try:
    pass
except Replaced:
    pass
