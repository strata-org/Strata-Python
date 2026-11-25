# PyLate v0 doesn't model dataclasses.is_dataclass, which the model of dataclasses declares.
import dataclasses

y = dataclasses.is_dataclass(1)
