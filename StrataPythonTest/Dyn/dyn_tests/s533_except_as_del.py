try:
    int("x")
except ValueError as e:
    pass
try:
    del e
    print("deleted")
except NameError as x:
    print("NameError", x)
