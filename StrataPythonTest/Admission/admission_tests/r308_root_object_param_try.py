# As in r306_root_object_param_absent, inside a try that handles the AttributeError: the program
# relies on x.indices raising, which it does for every value that outside code passes.
def h(x: object) -> int:
    try:
        return x.indices(3)[0]
    except AttributeError:
        return -1
