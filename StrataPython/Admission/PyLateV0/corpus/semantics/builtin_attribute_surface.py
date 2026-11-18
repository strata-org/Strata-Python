# Attributes a builtin value really has, but the analysis doesn't model: an
# int method, and `__class__` on a list, None and an instance. Each read is an
# open value with an obligation, not a guaranteed AttributeError.
class A:
    pass


def bits(n: int) -> int:
    return n.bit_length()


def list_class(x: list) -> type:
    return x.__class__


def none_class() -> object:
    return None.__class__


def instance_class(a: A) -> object:
    return a.__class__


r1 = bits(5)
r2 = list_class([1])
r3 = none_class()
r4 = instance_class(A())
