# As s581_builtins_keyerror_rebind, through the builtins module's dict: the write stops with a gap.
# If a later change models it, the `del` below must still raise NameError, as in CPython.
import builtins
builtins.__dict__["KeyError"] = ValueError
def f():
    global missing
    del missing
try:
    f()
except NameError as e:
    print("NameError:", e)
