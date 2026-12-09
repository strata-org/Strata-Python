# del __main__.helper: a gap: an attribute write to a module is not modelled.
import __main__
helper = 1
del __main__.helper; print("helper" in globals())
