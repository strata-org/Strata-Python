# Names that class declarations rely on have one binding: imported typing names, class names,
# builtins where a class statement can see them, and the names in bases, decorators and field
# annotations. Every binding form counts.
from typing import TypedDict, Optional
from mylib import Base

if flag:
    TypedDict = dict


class Movie(TypedDict):
    title: Optional[str]


class Movie(TypedDict):
    year: int


int = str
Base = object


class Sub(Base):
    pass


def patch():
    global Optional
    Optional = None


match 1:
    case Sub:
        pass

try:
    from typing import Dict
except ImportError:
    Dict = dict


class Shape:
    str = "x"
    name: str


def outer():
    class Inner(Base):
        pass

    if flag:
        class Inner2(Base):
            pass


class Patcher:
    global Base
    Base = dict


def make(list):
    class Inner3:
        pass

    return Inner3
