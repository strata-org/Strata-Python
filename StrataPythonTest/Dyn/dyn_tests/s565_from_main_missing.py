# from __main__ import of a name the module lacks: CPython's ImportError names the script's file, so
# it stops with a gap.
x = 1
from __main__ import nothere
