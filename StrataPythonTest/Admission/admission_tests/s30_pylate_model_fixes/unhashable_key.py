# {[]: 1} raises TypeError, so the handler's loop runs and certainly adds a key.
d = {"a": 1}
try:
    c = {[]: 1}
except Exception:
    for k in d:
        d["z"] = 1
print("no error")
