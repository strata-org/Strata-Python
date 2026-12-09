# object.__setattr__ on the module: a gap: an attribute write to a module is not modelled.
import __main__
helper = 1
object.__setattr__(__main__, "helper", 2); print(helper)
