# A value that the program writes into a model field stays the program's: after c.xs = [1] and
# c.xs.append("s"), the field xs, declared List[int], and get_xs, which returns self.xs in the
# library, give a list whose last element is a str. With such a library, CPython 3.12 raises
# AttributeError. By the trusted assumption about element types, the str keeps the type that the
# program gave it, so no stage may read c.get_xs()[-1] as an int.
# The pass admits the program and lists the analysis-based rules as unchecked, since PyLate v0
# doesn't analyse a module that imports a model. This becomes a real test once PyLate analyses
# modules that use models. (A list stored by name and written later, c.xs = l, is rejected:
# r289_model_schema_callbacks.)
import lib

c = lib.mk()
c.xs = [1]
c.xs.append("s")
print(c.get_xs()[-1].numerator)
