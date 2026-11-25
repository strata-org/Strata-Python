# Forms that the reject-by-default rules of the syntax, the layouts and the writes still admit: *
# in a call's arguments, in a display and in an assignment target, a slotted subclass of list, the
# bases list[int] and dict[str, tuple[int, int]], whose type arguments may be any types, a % format
# with a tuple, the !r conversion, and a write in __init__.
class Z(list):
    __slots__ = ("a",)


class K(list[int]):
    pass


class D(dict[str, tuple[int, int]]):
    pass


class P:
    def __init__(self):
        self.v = 1


def f(*args):
    return len(args)


xs = [1, 2]
ys = [*xs, 3]
a, *b = ys
print(f(*xs), ys, a, b, "%s-%s" % (1, 2), f"{a!r}", Z(), K(), D(), P().v)
