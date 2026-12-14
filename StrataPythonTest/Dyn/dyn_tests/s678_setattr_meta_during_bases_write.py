# A write to W's __bases__ calls the mro() of S, a metaclass over W, after it has recomputed W's
# MRO. S's slots still follow its old MRO, whose lookups of __setattr__ and __delattr__ find type's,
# so CPython writes to C, a class of S, inside that mro() with type's write, as the model does. The
# model then stops with a gap where the __bases__ write recomputes S's type slots.
class U:
    pass
class V:
    pass
class W(U):
    pass
armed = False
class MM(type):
    def mro(cls):
        if armed:
            C.x = 1
            print("in mro()", C.x)
            del C.x
            print(hasattr(C, "x"))
        return type.mro(cls)
class S(W, type, metaclass=MM):
    pass
class C(metaclass=S):
    pass
armed = True
W.__bases__ = (V,)
print([k.__name__ for k in S.__mro__])
