# A write to a class key that the class body binds is admitted by design (POMAD §4.9), but
# PyLate v0 doesn't model dunder writes yet; nor does it model a decorator copying __name__.
class P:
    def __init__(self, v: int) -> None:
        self.v = v


def other_init(self, v: int) -> None:
    self.v = v


def deco(f):
    def wrapper(*args):
        return f(*args)

    wrapper.__name__ = f.__name__
    return wrapper


P.__init__ = other_init
