# A write to a dict field reaches a model method's return: the program stores a str under "k" in
# the field d, declared dict[str, int], and get_d, which returns self.d in the library, then
# returns that dict. With such a library, CPython 3.12 raises AttributeError. By the trusted
# assumption about element types, the str keeps the type that the program gave it, so no stage may
# read c.get_d()["k"] as an int.
# The pass admits the program and lists the analysis-based rules as unchecked, since PyLate v0
# doesn't analyse a module that imports a model. This becomes a real test once PyLate analyses
# modules that use models.
import lib

c = lib.mk()
c.d["k"] = "s"
print(c.get_d()["k"].numerator)
