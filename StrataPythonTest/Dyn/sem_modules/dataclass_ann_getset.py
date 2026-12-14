# A getset descriptor as a dataclass's __annotations__ counts as None (inspect.get_annotations).
import dataclasses
print(type(int.real).__name__)

@dataclasses.dataclass
class D:
    __annotations__ = int.real

print(D.__doc__)
print(list(D.__dataclass_fields__))
print(D())
