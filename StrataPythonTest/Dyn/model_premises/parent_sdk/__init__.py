# CPython's stand-in for an SDK package that imports its child and then rebinds the child's name,
# against the warm-import premise.
from . import child

child = None
