# setattr writes its third argument into the model value c, so a value that may be program code
# is rejected (model-callbacks). In a module that a model value may reach, a setattr with a
# starred argument among its first three is rejected too, whatever its receiver: the starred
# argument may hold the receiver, the name or the value (the starred_* and star_* modules). A
# constant is admitted (constant.py).
import lib


def f() -> None:
    pass


c = lib.mk()
setattr(c, "a", f)
