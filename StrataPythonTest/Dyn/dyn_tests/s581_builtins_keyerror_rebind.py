# The translation of a `del` that CPython compiles to DELETE_GLOBAL matches a failure against
# `builtins.KeyError`, where CPython uses the built-in KeyError class itself. So the semantics must
# never rebind `builtins.KeyError`: here the write stops with a gap. If a later change models it,
# the `del` below must still raise NameError, as in CPython.
import builtins
builtins.KeyError = ValueError
def f():
    global missing
    del missing
try:
    f()
except NameError as e:
    print("NameError:", e)
