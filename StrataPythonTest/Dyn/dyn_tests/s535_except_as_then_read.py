try:
    int("x")
except ValueError as e:
    pass
try:
    print(e)
except NameError as x:
    print("NameError", x)
