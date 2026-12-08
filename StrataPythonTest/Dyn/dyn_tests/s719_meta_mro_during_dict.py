# Test: cls.__dict__ while the metaclass's mro() runs, before CPython adds the slot descriptor s
seen = []
def look(label, f):
    try:
        seen.append((label, f()))
    except Exception as e:
        seen.append((label, type(e).__name__, str(e)))
class A:
    x = 1
class Meta(type):
    def mro(cls):
        if cls.__name__ == "C":
            look("slot in dict", lambda: cls.__dict__["s"])
            look("y in dict", lambda: cls.__dict__["y"])
            look("__dict__ in dict", lambda: cls.__dict__["__dict__"])
        return super().mro()
class C(A, metaclass=Meta):
    __slots__ = ("s",)
    y = 2
for s in seen:
    print(s)
