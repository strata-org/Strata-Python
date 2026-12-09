# from __main__ import x of a bound x gives x.
x = 1


def f():
    from __main__ import x as y
    return y


print(f())
x = 2
print(f())
