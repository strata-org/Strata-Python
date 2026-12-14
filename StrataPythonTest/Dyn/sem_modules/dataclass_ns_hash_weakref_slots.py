# The key of gap_dataclass_ns_hash_weakref_bases, on a class with __slots__ = () whose instances
# have no dict: CPython's namespace of such a class holds no __weakref__ entry, so the insert
# compares the key with nothing. The model stops with a gap where the class is made, at the key,
# which isn't exactly a str.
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
C = type("C", (), {"__module__": __name__, "__slots__": (), S("x"): 1})
print("made")
dataclasses.dataclass(C)
print("done", calls, sorted(seen))
