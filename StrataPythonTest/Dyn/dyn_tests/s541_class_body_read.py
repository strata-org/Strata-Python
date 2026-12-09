# A class body reads a name absent from its namespace and from the globals, inside a handler:
# NameError, with the ValueError as its context.
def f():
    try:
        raise ValueError("v")
    except ValueError:
        try:
            class C:
                y = undefined_name
        except NameError as e:
            print(repr(e), repr(e.__context__))


f()
