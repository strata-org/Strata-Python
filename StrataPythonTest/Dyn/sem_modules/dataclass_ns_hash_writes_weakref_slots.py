# The same writes as in gap_dataclass_ns_hash_writes_weakref, on a class with __slots__ = (): its
# namespace holds no __weakref__ entry in CPython, which decorates it. The model stops with a gap
# where the class is made, at the key, which isn't exactly a str.
import dataclasses
armed = False
class K(str):
    def __hash__(self):
        global armed
        if armed:
            armed = False
            C.__weakref__ = 1
            del C.__weakref__
            print("changed")
        return str.__hash__(self)
C = type("C", (), {"__module__": __name__, "__slots__": (), K("k"): 1})
armed = True
try:
    dataclasses.dataclass(C)
    print("decorated")
except Exception as e:
    print(type(e).__name__, e)
print("fields", hasattr(C, "__dataclass_fields__"))
