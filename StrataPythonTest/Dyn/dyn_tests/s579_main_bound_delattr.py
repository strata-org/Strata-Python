# __main__.__delattr__: a gap: an attribute write to a module is not modelled.
import __main__
helper = 1
__main__.__delattr__("helper"); print("helper" in globals())
