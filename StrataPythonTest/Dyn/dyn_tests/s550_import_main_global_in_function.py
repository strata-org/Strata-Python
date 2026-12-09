# A function writes a global that it declares global; the module reads it by name and through
# __main__, inside and outside the function.
x = 1


def f():
    global x
    x = 2
    import __main__
    print(x, __main__.x)


f()
import __main__
print(__main__.x)
x = 5
print(x, __main__.x)
