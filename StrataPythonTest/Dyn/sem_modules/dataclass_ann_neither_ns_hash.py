# The namespace copy runs before the ValueError for an __annotations__ that is neither a dict nor
# None, and a getset descriptor counts as None after it.
import dataclasses

class S(str):
    def __hash__(self):
        print("hash", str.__str__(self))
        return str.__hash__(self)

C = type("C", (), {"__module__": __name__, S("x"): 1, "__annotations__": 5})
print("made")
try:
    dataclasses.dataclass(C)
except ValueError as e:
    print("ValueError", e)
G = type("G", (), {"__module__": __name__, S("g"): 1, "__annotations__": int.real})
print(dataclasses.dataclass(G).__doc__)
