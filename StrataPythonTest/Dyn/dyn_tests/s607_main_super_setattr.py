# super(...).__setattr__ on the module: a gap: an attribute write to a module is not modelled.
import __main__
helper = 1
super(type(__main__), __main__).__setattr__("helper", 2); print(helper)
