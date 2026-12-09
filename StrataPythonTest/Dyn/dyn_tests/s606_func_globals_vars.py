# f.__globals__ is vars(__main__): a gap: the module object gives the program no access to its dict.
import __main__
helper = 1
def f():
    pass
print(f.__globals__ is vars(__main__))
