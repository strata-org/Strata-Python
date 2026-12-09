# After __name__ = "renamed", the AttributeError of a missing attribute names "renamed".
import __main__
__name__ = "renamed"
try:
    __main__.nothere
except AttributeError as x:
    print(x, "|", x.name, x.obj is __main__)
