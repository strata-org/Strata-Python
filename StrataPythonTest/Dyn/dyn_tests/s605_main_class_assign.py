# __main__.__class__ = type(__main__): a gap: an attribute write to a module is not modelled.
import __main__
helper = 1
__main__.__class__ = type(__main__)
print("assigned", helper)
