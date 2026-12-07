# object.__delattr__ on a module.
import dataclasses
print("before")
object.__delattr__(dataclasses, "dataclass")
print(hasattr(dataclasses, "dataclass"))
