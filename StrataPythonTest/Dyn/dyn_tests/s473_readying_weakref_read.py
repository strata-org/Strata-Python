# A read of a class's __weakref__ while its metaclass's mro() runs raises AttributeError, as in
# CPython: the class's namespace gets its __weakref__ descriptor only after its MRO is set, and the
# metaclass, a subclass of type, gets none.
class M(type):
    def mro(cls):
        try:
            print(cls.__weakref__)
        except AttributeError as e:
            print("AttributeError", e)
        print(cls.__dict__['x'])
        return type.mro(cls)
class A(metaclass=M):
    x = 1
print("made")
