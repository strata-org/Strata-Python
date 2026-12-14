# A namespace key that is an instance of a str subclass and equals "__dict__": CPython runs no user
# code in the namespace copy here. The model stops with a gap where the class is made, at the key,
# which isn't exactly a str.
import dataclasses
class S(str): pass
C = type("C", (), {"__module__": __name__, S("__dict__"): 1, "__annotations__": {"x": int}})
print("made")
dataclasses.dataclass(C)
print("done", C.__doc__)
