# Metaclasses are out: deriving from type, through an alias or a library metaclass, the
# metaclass= keyword, and writing mro.
import abc

T = type


class M(type):
    pass


class M2(T):
    pass


class M3(abc.ABCMeta):
    pass


class C(metaclass=M):
    pass


M.mro = lambda cls: [cls, object]
