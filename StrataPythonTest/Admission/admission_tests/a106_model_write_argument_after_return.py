# A model function may return its argument: ident, declared to return List[int], returns the list
# [1] itself in the library, so after r.append("s") the value that it returned ends with a str.
# With such a library, CPython 3.12 raises AttributeError. By the trusted assumption about element
# types, the str keeps the type that the program gave it, so no stage may read r[-1] as an int.
# The pass admits the program and lists the analysis-based rules as unchecked, since PyLate v0
# doesn't analyse a module that imports a model. This becomes a real test once PyLate analyses
# modules that use models. (A list that the program passes by name, lib.ident(l), is rejected:
# r286_model_callbacks.)
import lib

r = lib.ident([1])
r.append("s")
print(r[-1].numerator)
