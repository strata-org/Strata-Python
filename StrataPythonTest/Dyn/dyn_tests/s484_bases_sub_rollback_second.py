# The second subclass's mro() raises: the first subclass's new MRO is undone too.
n = [-100]
class N(type):
    def mro(cls):
        n[0] += 1
        if n[0] == 2: raise ValueError("boom")
        return type.mro(cls)
class B: pass
class B2: pass
class H(B): pass
class G1(H, metaclass=N): pass
class G2(H, metaclass=N): pass
n[0] = 0
try:
    H.__bases__ = (B2,)
except ValueError as e:
    print("raised", e)
print([k.__name__ for k in H.__mro__], [k.__name__ for k in G1.__mro__], [k.__name__ for k in G2.__mro__])
print([k.__name__ for k in H.__bases__])
