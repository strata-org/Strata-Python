# A class statement whose metaclass's __prepare__ gives a namespace that already holds a key of a
# user class whose hash is that of "__dict__": CPython runs the key's __eq__ when type.__new__ adds
# that name; the model stops with a gap at the class's creation.
class K:
    def __hash__(self):
        return hash("__dict__")
    def __eq__(self, other):
        print("eq", other)
        return False
class M(type):
    @classmethod
    def __prepare__(mcls, name, bases):
        return {K(): 1}
class C(metaclass=M):
    pass
print("made")
