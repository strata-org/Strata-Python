# type(x) compared with a class.
class C:
    pass


same = type(C()) == C
