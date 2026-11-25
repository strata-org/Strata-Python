# popitem may remove the key "a", and so may a pop through the computed key "A".lower(): then get
# returns None, and a subscript raises KeyError. A pop through k, "a" or "b", removes one of them.
d = {"a": 1}
d.popitem()
v = d.get("a")
e = {"a": 1}
e.popitem()
try:
    u = e["a"]
except KeyError:
    u = "s"
t = u * 2
g = {"a": 1}
g.pop("A".lower())
w = g.get("a")
k = ["a", "b"][1]
m = {"a": 1, "b": 2}
m.pop(k)
x = m.get("a")
