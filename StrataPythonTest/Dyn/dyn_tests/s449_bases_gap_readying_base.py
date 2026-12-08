# A new base whose MRO is being computed, inside its own mro() at its creation, stops with a gap.
class A: pass
class D(A): pass
class M(type):
    def mro(cls):
        if cls.__name__ == "C":
            print("inside")
            try:
                D.__bases__ = (cls,)
                print("written")
            except TypeError as e:
                print("TypeError", e)
        return type.mro(cls)
class C(A, metaclass=M): pass
print([k.__name__ for k in D.__mro__])
