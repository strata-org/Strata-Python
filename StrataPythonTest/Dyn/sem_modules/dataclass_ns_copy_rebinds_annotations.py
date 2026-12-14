# A key's __hash__ replaces the class's __annotations__ during the namespace copy: get_annotations
# keeps the object that it read before the copy.
import dataclasses
armed = False
class S(str):
    def __hash__(self):
        global armed
        if armed:
            armed = False
            C.__annotations__ = {"z": int}
        return str.__hash__(self)
C = type("C", (), {"__module__": __name__, "__annotations__": {"x": int}, S("k"): 1})
armed = True
dataclasses.dataclass(C)
print(C.__doc__)
print(C.__annotations__)
