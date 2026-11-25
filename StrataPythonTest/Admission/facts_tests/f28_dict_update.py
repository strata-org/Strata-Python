# An update may replace the value of the key "a" through another key that may be "a": the
# computed key "A".lower(), in a mapping or in a pair, or k, which is "a" or 1. An update through
# ds[0] may write to either dict of ds, so ds[1] may lack the key "a" after it.
h = {"a": 1}
h.update({"A".lower(): "s"})
v = h["a"]
p = {"a": 1}
p.update([("A".lower(), "s")])
w = p["a"]
k = ["a", 1][1]
q = {"a": 1}
q.update([(k, "s")])
x = q["a"]
ds = [{"b": 1}, {"c": 2}]
ds[0].update({"a": "s"})
y = ds[1].get("a", 0)
ds[0].update(a="s")
z = ds[1].get("a", 0)
