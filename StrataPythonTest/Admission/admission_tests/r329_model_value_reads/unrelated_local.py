# The module-level write c.a = f puts the program function f into the model value c, so f is
# rejected (model-callbacks). An unused function binds a local c of its own, which doesn't change
# what the module's c holds: unrelated_local_other.py spells that local d.
import lib


def f() -> None:
    pass


c = lib.mk()
c.a = f


def unused() -> None:
    c = 1
