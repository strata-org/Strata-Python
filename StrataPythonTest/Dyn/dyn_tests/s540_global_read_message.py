# A global read that misses in a function, inside a handler: the message, e.name and __context__.
def f():
    try:
        raise ValueError("v")
    except ValueError:
        try:
            undefined_name
        except NameError as e:
            print(repr(e), e.name, repr(e.__context__), e.__suppress_context__, e.__cause__)


f()
