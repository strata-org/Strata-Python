# Adds an attribute to the module `typing`, which the semantics fixes, through
# `object.__setattr__`: it stops with the gap of a model module's write, where CPython writes the
# module.
import typing
try:
    object.__setattr__(typing, "extra", 42)
except (TypeError, AttributeError) as e:
    print(type(e).__name__)
else:
    print("wrote")
