# A `del` of a global that CPython compiles to DELETE_GLOBAL (in a function or a class body that
# declares the name `global`, or at module level when any `global` statement names it) turns only a
# KeyError into NameError. Any other module-level `del` is a DELETE_NAME, which turns any failure
# into NameError.
x = 1
z = 3
w = 4
def f():
    global x
    del x
def g():
    global z
def h():
    global x
    try:
        del x
    except NameError as e:
        print("f again:", e)
f()
h()
del z
try:
    del z
except NameError as e:
    print("module z:", e)
y = 2
del y
try:
    del y
except NameError as e:
    print("module y:", e)
class C:
    global w
    del w
try:
    class D:
        global w
        del w
except NameError as e:
    print("class w:", e)
