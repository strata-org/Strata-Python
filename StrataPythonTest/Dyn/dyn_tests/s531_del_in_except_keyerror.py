# "del x" of an unbound global inside "try ... except KeyError": CPython raises NameError, which
# the KeyError handler doesn't catch. py.delItem's KeyError edge must go to the NameError block.
def f():
    global undefined_global
    try:
        try:
            del undefined_global
        except KeyError:
            return "caught KeyError"
    except NameError as e:
        return repr(e)


print(f())
try:
    try:
        del other_undefined
    except KeyError:
        print("caught KeyError")
except NameError as e:
    print(repr(e))
