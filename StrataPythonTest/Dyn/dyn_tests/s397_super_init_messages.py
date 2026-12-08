# The argument errors of super(...), super.__init__ and a subclass of super, each as CPython words it.
class X:
    pass


class A(X):
    pass


class MS(super):
    pass


def attempt(label, g):
    try:
        print(label, g())
    except TypeError as e:
        print(label, "TypeError", e)


a = A()
s = super(A, a)
attempt("call, keyword", lambda: super(A, a, x=1))
attempt("call, three", lambda: super(A, a, 3))
attempt("call, not a type", lambda: super(5, a))
attempt("call, None", lambda: super(None, a))
attempt("call, bad object", lambda: super(A, 5))
attempt("call, keyword before count", lambda: super(A, a, 3, x=1))
attempt("call, keyword before type", lambda: super(5, a, x=1))
attempt("key function, not a type", lambda: sorted([5, 6], key=super))
attempt("key function, None", lambda: sorted([None], key=super))
attempt("super.__call__, not a type", lambda: super.__call__(5, a))
attempt("init, keyword", lambda: super.__init__(s, A, a, x=1))
attempt("init, three", lambda: super.__init__(s, A, a, 3))
attempt("init, not a type", lambda: super.__init__(s, 5, a))
attempt("init, None", lambda: super.__init__(s, None, a))
attempt("init, bad object", lambda: super.__init__(s, A, 5))
attempt("subclass, keyword", lambda: MS(A, a, x=1))
attempt("subclass, three", lambda: MS(A, a, 3))
attempt("subclass, not a type", lambda: MS(5, a))
attempt("subclass, bad object", lambda: MS(A, 5))
attempt("subclass, None", lambda: MS(None, a))
attempt("type call, three", lambda: type.__call__(super, A, a, 3))
attempt("type call, not a type", lambda: type.__call__(super, 5, a))
attempt("type call, None", lambda: type.__call__(super, None, a))
attempt("type of one with a keyword, direct", lambda: type(5, x=1))
attempt("type of one with a keyword, type call", lambda: type.__call__(type, 5, x=1))
attempt("type of one, type call", lambda: type.__call__(type, 5))
attempt("type of two, type call", lambda: type.__call__(type, 1, 2))
