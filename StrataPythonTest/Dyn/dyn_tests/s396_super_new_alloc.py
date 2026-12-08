# super.__new__ only makes an empty super object; super.__init__ checks its arguments and fills it.
class X:
    def f(self):
        return "X.f"


class A(X):
    def f(self):
        return "A.f"


class MS(super):
    pass


def attempt(label, g):
    try:
        print(label, g())
    except AttributeError as e:
        print(label, "AttributeError", e)
    except TypeError as e:
        print(label, "TypeError", e)


a = A()
attempt("new, then f", lambda: super.__new__(super, A, a).f())
attempt("new with a bad object", lambda: type(super.__new__(super, A, 5)).__name__)
attempt("new without arguments", lambda: type(super.__new__(super)).__name__)
attempt("new with a keyword", lambda: type(super.__new__(super, x=1)).__name__)
e = super.__new__(super)
attempt("empty, f", lambda: e.f)
attempt("empty, callable", lambda: callable(e))


class D:
    s = e


attempt("empty, read on its class", lambda: D.s is e)
sup = super(A, a)


class E:
    s = sup
    m = classmethod(sup)


attempt("filled, read through an instance", lambda: E().s is sup)
attempt("filled classmethod, read on its class", lambda: E.m is sup)
super.__init__(e, A, a)
attempt("init, then f", lambda: e.f())
s = super(A, a)
super.__init__(s, X, a)
attempt("second init, f", lambda: s.f())
t = super(A, a)
attempt("failing second init", lambda: super.__init__(t, X, 5))
attempt("kept binding, f", lambda: t.f())
attempt("subclass, new, f", lambda: MS.__new__(MS).f)
attempt("subclass call, f", lambda: MS(A, a).f())
attempt("super of an int, f", lambda: super(int, 3).f)
attempt("super of a bool, add", lambda: super(bool, True).__add__(1))
