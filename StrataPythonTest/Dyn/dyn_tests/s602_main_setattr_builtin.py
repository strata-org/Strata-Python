# setattr(__main__, "helper", 2): a gap: an attribute write to a module is not modelled.
import __main__
helper = 1
setattr(__main__, "helper", 2); print(helper)
