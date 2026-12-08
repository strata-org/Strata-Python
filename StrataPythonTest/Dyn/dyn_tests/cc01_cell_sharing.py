# Closures share the cell of each variable that they capture: a write through one closure is seen
# by the function that made it and by every other closure over the variable, and each call of that
# function makes new cells.
def pair():
    x = []
    def add(v):
        x.append(v)
    def get():
        return x
    def reset():
        nonlocal x
        x = []
    return add, get, reset

add, get, reset = pair()
add(1)
add(2)
print(get())
reset()
add(3)
print(get())
add2, get2, _ = pair()
add2(9)
print(get(), get2())

def counter():
    n = 0
    def inc():
        nonlocal n
        n += 1
        return n
    inc()
    inc()
    return n, inc
n, inc = counter()
print(n, inc(), inc())

def outer():
    x = 1
    def middle():
        def inner():
            return x
        return inner
    f = middle()
    x = 2
    return f()
print(outer())
