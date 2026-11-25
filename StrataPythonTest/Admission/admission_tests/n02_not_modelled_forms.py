# Forms that PyLate v0 doesn't model, so they are not yet admitted: a builtin is checked by its
# name whatever the module binds; module dunders; reading __class__; property and super other
# than @property and super(); getattr as a value; dunders it doesn't dispatch. @classmethod and
# @staticmethod on methods are admitted.
def unused(getattr):
    return 0


g = getattr
if False:
    sorted = None
xs = sorted([3, 1])
m = __name__
p = property(unused)


class C:
    @staticmethod
    def s():
        pass

    @classmethod
    def k(cls):
        pass

    def __enter__(self):
        return self

    def __new__(cls):
        return super(C, cls).__new__(cls)

    def __init_subclass__(cls):
        pass

    def __iadd__(self, o):
        return self

    def __get__(self, o, t):
        return 0

    __len__ = lambda self: 0


c = C()
k = c.__class__
