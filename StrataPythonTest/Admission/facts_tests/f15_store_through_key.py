# The store through k replaces d["a"] when k is "a", so the fact on d["a"] is int or str.
k = "a" if len([1]) < 5 else "b"
d = {"a": 1}
d[k] = "x"
y = d["a"]
e = {"a": 1, k: "x"}
w = e["a"]
