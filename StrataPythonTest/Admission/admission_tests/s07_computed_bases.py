# A base the pass can't resolve could be anything, e.g. a subclass of type or of dict.
bases = (object,)


def make():
    return object


class A(*bases):
    pass


class B(make()):
    pass


class M(**{"metaclass": type}):
    pass


def make_sub(B):
    class D(B):
        def __getitem__(self, k):
            return 0

    return D


Pick = [dict][0]


class E(Pick):
    pass


class F(object.__class__):
    pass
