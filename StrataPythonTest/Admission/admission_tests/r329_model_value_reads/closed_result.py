# total += lib.count() may give total the library's value, whatever count's declared result: a
# library subclass of int may add a reflected method. The rule reads a name's bindings in any order,
# so each augmented assignment, the first too, writes a value that isn't a constant into a value
# that the models give, and both are rejected (model-callbacks), as one alone would be.
import lib


total = 0
total += lib.count()
total += lib.count()
