# A read after the global was deleted: NameError with the same message.
x = 1
del x


def f():
    try:
        return x
    except NameError as e:
        return repr(e)


print(f())
