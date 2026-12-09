# the module type's __dict__ descriptor: a gap: the module object gives the program no access to its dict.
import __main__
helper = 1
print(type(type(__main__).__dict__["__dict__"].__get__(__main__)).__name__)
