# A builtin read inside "try ... except KeyError": CPython's read raises nothing, so the handler
# never runs.
def f():
    try:
        y = len
    except KeyError:
        return "caught"
    return "read " + str(y is len)


print(f())
