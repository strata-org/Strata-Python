# A module __getattr__: CPython's hasattr calls it for a missing attribute of __main__ (PEP 562),
# so hasattr stops with a gap.
def __getattr__(name):
    print("called", name)
    raise AttributeError(name)
import __main__
print(hasattr(__main__, "nothere"))
