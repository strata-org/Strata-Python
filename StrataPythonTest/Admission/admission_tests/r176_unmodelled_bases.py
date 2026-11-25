# A base is admitted only if the rules model its layout and its class creation: object, a program
# class, a builtin exception, a builtin collection, a typing alias of list, dict, set or tuple,
# TypedDict or FrozenInstanceError. Every other base is rejected (computed-base): CPython 3.12
# fails to create each of these classes except N.
class B(len):
    pass


class A(range):
    pass


class E(bool):
    pass


class I(slice):
    pass


class C(Exception, int):
    pass


class H(float, int):
    pass


class D(int, str):
    pass


class N(int):
    pass
