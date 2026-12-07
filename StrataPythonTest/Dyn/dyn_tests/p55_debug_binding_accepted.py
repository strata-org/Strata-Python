# CPython's compiler accepts these uses of the name __debug__, which bind no name __debug__.

def never_called(o, f):
    global __debug__
    o.__debug__ += 1
    del o.__debug__
    import a.__debug__
    f(**{"__debug__": 1})


print("defined")
