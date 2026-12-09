# type(__main__).__setattr__: a gap: an attribute write to a module is not modelled.
import __main__
helper = 1
type(__main__).__setattr__(__main__, "helper", 2); print(helper)
