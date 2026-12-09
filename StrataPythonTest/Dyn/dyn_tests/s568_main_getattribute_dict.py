# object.__getattribute__(__main__, "__dict__"): a gap: the module object gives the program no access to its dict.
import __main__
helper = 1
print(type(object.__getattribute__(__main__, "__dict__")).__name__)
