# dir(__main__): a gap: the module object gives the program no access to its dict.
import __main__
helper = 1
print("helper" in dir(__main__))
