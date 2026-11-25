# A base that is one of two classes.
class A:
    pass


class B:
    pass


class C(A if len("ab") == 2 else B):
    pass


c = C()
