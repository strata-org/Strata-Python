def f():
    global e
    try:
        int("x")
    except ValueError as e:
        pass
f()
try:
    del e
    print("deleted")
except NameError as x:
    print("NameError", x)
