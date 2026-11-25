# A stub may return a PySpec model class when the types of its declared fields are closed:
# scalars, literals, closed model classes, generics with type arguments, aliases of such types,
# and the class itself; so must be those of its nested classes, the classes that its class
# variables name, and its model subclasses. A stub's parameters don't need closed types.
from typing import List, Optional
import lib
from lib import P, Q
from lib2 import P2


def plain() -> P: ...


def nested() -> Q: ...


def subclass() -> lib.R: ...


def recursive() -> lib.Rec: ...


def no_fields() -> lib.E: ...


def aliased() -> P2: ...


def in_generic() -> Optional[List[lib.Q]]: ...


def shared_alias() -> lib.S: ...


def nested_class() -> lib.Outer: ...


def class_variable() -> lib.W: ...


def open_parameter(o: lib.Open) -> int: ...


x = plain().x
