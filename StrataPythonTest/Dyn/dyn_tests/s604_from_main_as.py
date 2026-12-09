# from __main__ import helper as h: CPython's result.
import __main__
helper = 1
from __main__ import helper as h; print(h)
