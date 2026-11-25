# Two returns of a model method may be the same list: ys and zs are both self.xs in the library, so
# a write through ys reaches zs. With such a library, CPython 3.12 raises AttributeError. By the
# trusted assumption about element types, the str keeps the type that the program gave it, so no
# stage may read zs[-1] as an int.
# The pass admits the program and lists the analysis-based rules as unchecked, since PyLate v0
# doesn't analyse a module that imports a model. This becomes a real test once PyLate analyses
# modules that use models.
import lib

c = lib.mk()
ys = c.get_xs()
zs = c.get_xs()
ys.append("s")
print(zs[-1].numerator)
