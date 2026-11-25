# type(x) compared with == or !=, also in a chain.
class C:
    pass


c = C()
print(type(c) == C, type(c) != int, C == type(c) != int, type(c) == type(C()))
