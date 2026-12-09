# hasattr and getattr of a global: CPython's result.
import __main__
helper = 1
print(hasattr(__main__, "helper"), getattr(__main__, "helper"))
