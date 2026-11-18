# The second pop raises IndexError, so the handler's loop runs and certainly adds a key.
d = {"a": 1}
xs = [1]
a = xs.pop()
try:
    b = xs.pop()
except IndexError:
    for k in d:
        d["z"] = 1
print("no error")
