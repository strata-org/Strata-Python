# The same at module level.
y = [1, 2]
try:
    d = {x: y for x in [0] for y in y}
    print("ok", d)
except UnboundLocalError as e:
    print("UnboundLocalError", e)
except NameError as e:
    print("NameError", e)
print(y)
