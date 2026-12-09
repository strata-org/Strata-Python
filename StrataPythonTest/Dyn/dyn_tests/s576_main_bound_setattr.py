# __main__.__setattr__: a gap: an attribute write to a module is not modelled.
import __main__
helper = 1
__main__.__setattr__("helper", 2); print(helper)
