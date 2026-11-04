# A denied member of sys is rejected wherever the program names it, also as a value that other
# code calls later, even with a model of sys.
import functools
import sys

f = sys.setrecursionlimit
f(100)
list(map(sys.setrecursionlimit, [100]))
g = functools.partial(sys.set_int_max_str_digits, 640)
hooks = [sys.excepthook]
