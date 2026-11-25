# A model method's declared element types don't hold for what the program stored: the program
# appends a str to the field xs, declared List[int], and get_xs, which returns self.xs in the
# library, then returns a list whose last element is that str. With such a library, CPython 3.12
# raises AttributeError. By the trusted assumption about element types, the str keeps the type
# that the program gave it, so no stage may read c.get_xs()[-1] as an int.
# The pass admits the program and lists the analysis-based rules as unchecked, since PyLate v0
# doesn't analyse a module that imports a model. This becomes a real test once PyLate analyses
# modules that use models.
import lib

c = lib.mk()
c.xs.append("s")
print(c.get_xs()[-1].numerator)
