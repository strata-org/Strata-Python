# CPython 3.12 evaluates the value of a module-level type alias at once, so the value gets the
# rules of an evaluated annotation (annotations): each of these assignments but B raises
# TypeError.
from typing import Dict, List, Union

A = Dict[int]
B = List[int]
C = B[str]
D = Dict[int, int, int]
E = List[Union]
print(1)
