# A value that a model declares float may also be an int, by the return test's promotions, and
# float has no numerator: so lib.f_float().numerator, which raises AttributeError on a float, is
# rejected (unmodelled-member).
import lib

n = lib.f_float().numerator
