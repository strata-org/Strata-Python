# A TypedDict of another program module: its items are read as specs in that module, through a
# module's attribute and through an import of the class.
import lib
from lib import TD

t: lib.TD = {"x": "a"}
print(t, lib.TD(x="a"), TD(x="b"), TD(x=1))
