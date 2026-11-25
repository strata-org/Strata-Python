# A field of a model class may have a value in the class body (fetch: int = 0), which hides a
# base's method of that name, so the lookup stops at the class that declares the field. A class
# variable bound to the name of the class's own field may read the field's value: it is ambiguous.
import lib

r = lib.D.fetch(lib.D())
n = len(lib.D())
ok = lib.C.fetch(lib.C())
m = len(lib.C())
k = lib.E.K()
