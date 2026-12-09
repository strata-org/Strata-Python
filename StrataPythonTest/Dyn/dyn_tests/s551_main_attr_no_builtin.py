# m.x has no builtins fallback: __main__.len raises AttributeError, with its name and object.
import __main__
try:
    __main__.len
except AttributeError as e:
    print(e, "|", e.name, e.obj is __main__)
