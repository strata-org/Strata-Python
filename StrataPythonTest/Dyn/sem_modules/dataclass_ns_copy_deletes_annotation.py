# A key's __hash__ deletes an annotation during the namespace copy.
import dataclasses
anns = {"x": int, "y": str}
armed = False
class S(str):
    def __hash__(self):
        if armed and "y" in anns:
            del anns["y"]
        return str.__hash__(self)
C = type("C", (), {"__module__": __name__, "__annotations__": anns, S("k"): 1})
armed = True
dataclasses.dataclass(C)
print(C.__doc__)
