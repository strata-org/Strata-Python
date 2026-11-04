# Module dunders that reach the import system or the builtins, and a module-level __getattr__
# bound in every form.
L = __loader__
s = __spec__
p = print
__builtins__ = {"len": lambda x: 42}
if True:
    def __getattr__(name):
        return name


def setup():
    global __dir__
    __dir__ = None


fs = [(__getattr__ := (lambda n: n)) for _ in [1]]


class C:
    match fs:
        case __del__:
            pass
