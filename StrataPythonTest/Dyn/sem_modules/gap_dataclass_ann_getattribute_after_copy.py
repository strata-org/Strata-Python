# A key's __hash__ in the namespace copy gives the __annotations__ object's class a __getattribute__
# that answers __class__ with dict, so isinstance(ann, dict) after the copy runs it.
import dataclasses
class A:
    def __getitem__(self, k):
        return int
armed = False
class S(str):
    def __hash__(self):
        global armed
        print("hash")
        if armed:
            armed = False
            def ga(self, n):
                if n == "__class__":
                    print("class read")
                    return dict
                if n == "keys":
                    return lambda: ["x"]
                raise AttributeError(n)
            A.__getattribute__ = ga
        return str.__hash__(self)
C = type("C", (), {"__module__": __name__, "__annotations__": A(), S("k"): 1})
print("made")
armed = True
try:
    dataclasses.dataclass(C)
    print(C.__doc__)
except Exception as e:
    print(type(e).__name__, e)
