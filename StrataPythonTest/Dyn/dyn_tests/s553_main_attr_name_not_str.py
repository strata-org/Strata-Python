# A __name__ that is no str: CPython builds another message, so the lookup stops with a gap.
import __main__
__name__ = 5
try:
    __main__.nothere
except AttributeError as x:
    print(x)
