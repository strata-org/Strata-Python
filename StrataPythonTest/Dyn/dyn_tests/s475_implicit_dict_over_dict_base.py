# Test: a class whose best base's instances have a __dict__, or whose own instances have none, gets
# no __dict__ descriptor of its own, also on a metaclass's subclass and when the best base is not the
# first base
class V(Exception):
    def __init__(self):
        self.__dict__["q"] = 5
class W(V):
    pass
class M(type):
    pass
class N(M):
    pass
class A(metaclass=N):
    x = 1
print(V().q, W().q, type(W().__dict__).__name__)
for c in [V, W, N]:
    try:
        c.__dict__["__dict__"]
    except KeyError as e:
        print(c.__name__, "KeyError", e)
print(type(A.__dict__).__name__, A.__dict__["x"])
class S:
    __slots__ = ()
    __dict__ = 5
class E(Exception):
    pass
class F(E, S):
    pass
class G(S, E):
    pass
f = F()
f.y = 1
g = G()
g.y = 1
print(f.__dict__, g.__dict__)
class T:
    __slots__ = ('x',)
print(hasattr(T(), '__dict__'))
