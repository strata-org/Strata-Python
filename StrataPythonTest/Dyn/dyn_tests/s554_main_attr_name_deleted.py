# A deleted __name__: CPython builds another message, so the lookup stops with a gap.
import __main__
del __name__
try:
    __main__.nothere
except AttributeError as x:
    print(x)
