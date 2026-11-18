# (10 ** 400) / 2 raises OverflowError, so the handler's loop runs and certainly adds a key.
d = {"a": 1}
n = 10 ** 400
try:
    f = n / 2
except OverflowError:
    for k in d:
        d["z"] = 1
print("no error")
