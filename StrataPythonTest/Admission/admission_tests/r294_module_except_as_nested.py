# A handler nested in another's body that binds the same name deletes it when it ends, so a later
# read in the outer body, also one that a loop around both repeats, is outside the handlers that
# bind the name. CPython raises NameError at each read after the inner handler.
try:
    raise ValueError("v")
except ValueError as e:
    try:
        raise KeyError("k")
    except KeyError as e:
        pass
    print(e)

try:
    raise ValueError("v")
except ValueError as f:
    try:
        raise KeyError("k")
    except KeyError as f:
        pass
    try:
        print(f)
    except NameError:
        pass

try:
    raise ValueError("v")
except ValueError as g:
    for i in range(2):
        print(g)
        try:
            raise KeyError("k")
        except KeyError as g:
            pass
