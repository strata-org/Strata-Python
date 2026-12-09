# A module __getattr__: CPython calls it for a missing attribute of __main__ (PEP 562), so the
# read stops with a gap.
def __getattr__(name):
    return "via __getattr__ " + name
import __main__
print(__main__.nothere)
