# A write through an alias of a model method's return reaches its next return: ys is the list that
# get_xs returns, which is self.xs in the library, so after ys.append("s") the next call of get_xs
# returns a list whose last element is a str. With such a library, CPython 3.12 raises
# AttributeError. By the trusted assumption about element types, the str keeps the type that the
# program gave it, so no stage may read c.get_xs()[-1] as an int.
# The pass admits the program and lists the analysis-based rules as unchecked, since PyLate v0
# doesn't analyse a module that imports a model. This becomes a real test once PyLate analyses
# modules that use models.
import lib

c = lib.mk()
ys = c.get_xs()
ys.append("s")
print(c.get_xs()[-1].numerator)
