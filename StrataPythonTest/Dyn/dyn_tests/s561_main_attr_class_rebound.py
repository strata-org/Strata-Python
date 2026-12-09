# __main__.__class__ after the global __class__ = 5: the module type's attribute wins, so a gap.
__class__ = 5
import __main__
print(__main__.__class__)
