# An exception from a key's __hash__ during the namespace copy leaves the dataclass call.
import dataclasses

class S(str):
    n = 0
    def __hash__(self):
        S.n += 1
        print("hash", S.n)
        if S.n == 3:
            raise RuntimeError("boom")
        return str.__hash__(self)

C = type("C", (), {"__module__": __name__, S("x"): 1})
print("made")
try:
    dataclasses.dataclass(C)
except RuntimeError as e:
    print("RuntimeError", e)
print("done")
