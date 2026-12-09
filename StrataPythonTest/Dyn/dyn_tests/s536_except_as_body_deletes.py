try:
    int("x")
except ValueError as e:
    del e
print("after")
try:
    e
except NameError as x:
    print("NameError", x)
