class S(str):
    def __lt__(self, o):
        print("S.__lt__")
        return str.__lt__(self, o)
    def __gt__(self, o):
        print("S.__gt__")
        return str.__gt__(self, o)
    __hash__ = str.__hash__
def f():
    pass
f.x = 0
f.__dict__[S('zz')] = 1
class A:
    pass
A.m = f
bm = A().m
print("before")
raise AttributeError("no colour", name="colour", obj=bm)
