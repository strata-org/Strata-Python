# vars(__main__): a gap: the module object gives the program no access to its dict.
import __main__
helper = 1
print(type(vars(__main__)).__name__)
