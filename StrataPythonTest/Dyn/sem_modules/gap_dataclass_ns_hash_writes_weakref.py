# A namespace key whose hash, in inspect.get_annotations's copy of the namespace, writes and then
# deletes the class's __weakref__: in CPython, that deletes the __weakref__ entry that type.__new__
# put in the namespace, and the copy's lookup of it raises KeyError. The model stops with a gap
# earlier, where the class is made, at the key, which isn't exactly a str.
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
C = type("C", (), {"__module__": __name__, K("k"): 1})
armed = True
try:
    dataclasses.dataclass(C)
    print("decorated")
except Exception as e:
    print(type(e).__name__, e)
print("fields", hasattr(C, "__dataclass_fields__"))
