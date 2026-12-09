# __main__.__getattribute__("__dict__"): a gap: the module object gives the program no access to its dict.
import __main__
helper = 1
print(type(__main__.__getattribute__("__dict__")).__name__)
