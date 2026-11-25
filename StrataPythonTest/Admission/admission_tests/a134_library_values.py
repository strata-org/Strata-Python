# A value that a library returns may have any name that its model doesn't declare, so a read of a
# name that no type and no program class has is left to the analysis-based rule
# model-special-methods: getattr with a default is admitted there.
import lib

o = lib.make()
print(getattr(o, "nosuch", 0))
