# Bases and except types that stand for one of several classes: each rule must hold for every
# class that they may be, and a class may have at most 4 MROs.
class A:
    pass


class B:
    pass


def make() -> object:
    return A


flag = len("ab") == 2
D = dict if flag else list


class C(D):
    def __getitem__(self, k: int) -> int:
        return 1


class M(type if flag else object):
    pass


class F(make()):
    pass


bs = (A,)


class G(*bs):
    pass


class H(A if flag else 3):
    pass


class Many(A if flag else B, ValueError if flag else KeyError, Exception if flag else LookupError):
    pass


class Wide(A if flag else B, int):
    pass


class Wider(Wide, A if flag else B):
    pass


class Widest(Wider, A if flag else B):
    pass


K = A if flag else B
K.x = 1
E = ValueError if flag else A


class Err(ValueError if flag else A):
    pass


def f() -> int:
    try:
        return 1
    except E:
        return 2
    except Err:
        return 3
