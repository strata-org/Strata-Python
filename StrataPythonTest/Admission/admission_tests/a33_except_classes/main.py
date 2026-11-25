# An except type that names an exception class when its clause is tested is admitted: a builtin,
# a program class through an import, an alias or a module, a frozen dataclass, and a class that a
# spec declares with an exception base (a33_except_classes.specs).
import json
import a
from a import E as F
from a import Alias
from dataclasses import dataclass

G = F


@dataclass(frozen=True)
class D(Exception):
    code: int


try:
    json.loads("{")
except json.JSONDecodeError:
    pass
except (F, a.E):
    pass
except Alias:
    pass
except G:
    pass
except D:
    pass
except ValueError:
    pass
