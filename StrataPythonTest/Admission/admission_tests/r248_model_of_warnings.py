# CPython 3.12's warnings.catch_warnings() keeps the warnings module in _module, but the pass reads
# no model of warnings, a CPython module without a list of admitted members
# (r248_model_of_warnings.specs): the import and warnings.catch_warnings are rejected.
import warnings

w = warnings.catch_warnings()
print(w._module)
