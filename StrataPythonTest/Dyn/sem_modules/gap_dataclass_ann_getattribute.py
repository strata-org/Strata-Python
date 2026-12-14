# The __annotations__ object's __getattribute__ runs in isinstance(ann, GetSetDescriptorType),
# before the namespace copy hashes the keys, and again in isinstance(ann, dict) after it.
import dataclasses
class A:
    def __getattribute__(self, name):
        print("getattribute", name)
        return A
class S(str):
    def __hash__(self):
        print("hash")
        return str.__hash__(self)
C = type("C", (), {"__module__": __name__, "__annotations__": A(), S("k"): 1})
print("made")
try:
    dataclasses.dataclass(C)
except ValueError:
    print("ValueError")
