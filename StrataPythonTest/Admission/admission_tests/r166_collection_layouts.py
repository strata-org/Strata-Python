# CPython 3.12 creates a class only if its bases' instance layouts form a chain. Each builtin
# collection has a layout of its own, and so does a subclass with a nonempty __slots__, which
# tuple and bytes refuse, also when __slots__ is a single string: each of these class statements
# raises TypeError.
class X(dict, list):
    pass


class Y(str, ValueError):
    pass


class Z(list):
    __slots__ = ("a",)


class W(set):
    __slots__ = ("a",)


class V(Z, W):
    pass


class T(tuple):
    __slots__ = ("a",)


class S(tuple):
    __slots__ = "a"
