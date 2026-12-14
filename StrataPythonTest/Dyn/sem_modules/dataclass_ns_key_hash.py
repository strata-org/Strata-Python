# inspect.get_annotations copies the class's namespace with dict(vars(cls)), which hashes each key
# twice: a key's own __hash__ runs there.
import dataclasses

class S(str):
    def __hash__(self):
        print("hash", str.__str__(self))
        return str.__hash__(self)

C = type("C", (), {"__module__": __name__, S("x"): 1, "y": 2, S("z"): 3})
print("made")
D = dataclasses.dataclass(C)
print("done", D is C)
