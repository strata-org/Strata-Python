# The key of gap_dataclass_ns_hash_weakref, on a class with slots of its own whose second base gives
# weak references and whose best base doesn't: CPython's namespace of such a class holds the
# __weakref__ entry too, which the copy compares the key with. The model stops with a gap where the
# class is made, at the key, which isn't exactly a str. How many times CPython compares depends on
# the hash seed, so the program prints the names that the key was compared with.
import dataclasses
calls = 0
seen = set()
class S(str):
    def __hash__(self):
        global calls
        calls += 1
        if calls == 3:
            return hash("__weakref__")
        return str.__hash__(self)
    def __eq__(self, other):
        seen.add(other)
        return str.__eq__(self, other)
class W:
    pass
C = type("C", (Exception, W), {"__module__": __name__, "__slots__": ("y",), S("x"): 1})
print("made")
dataclasses.dataclass(C)
print("done", calls, sorted(seen))
