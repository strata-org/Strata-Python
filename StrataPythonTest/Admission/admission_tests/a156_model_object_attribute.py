# A library object may hold a module, as CPython 3.12's warnings.catch_warnings() does in _module.
# The model class K declares _module, so the member rules count w._module as a read that may
# succeed, and the pass admits it: the verdict rests on the trusted assumption that no value that a
# library stores in an object that it hands out reaches a module object (faithful-models).
import lib

w = lib.Holder()
print(w._module)
