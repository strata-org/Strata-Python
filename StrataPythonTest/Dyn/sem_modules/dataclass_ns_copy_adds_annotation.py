# A key's __hash__ adds an annotation during the namespace copy: get_annotations reads the
# annotations after the copy.
import dataclasses
anns = {"x": int}
armed = False
class S(str):
    def __hash__(self):
        if armed:
            anns["y"] = str
        return str.__hash__(self)
C = type("C", (), {"__module__": __name__, "__annotations__": anns, S("k"): 1})
armed = True
dataclasses.dataclass(C)
print(C.__doc__)
print(list(C.__dataclass_fields__))
