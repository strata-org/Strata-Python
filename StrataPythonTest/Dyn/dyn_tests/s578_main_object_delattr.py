# object.__delattr__ on the module: a gap: an attribute write to a module is not modelled.
import __main__
helper = 1
object.__delattr__(__main__, "helper"); print("helper" in globals())
