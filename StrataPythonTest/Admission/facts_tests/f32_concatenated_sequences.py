# A list or a tuple that + or * makes holds the elements of its operands, so dict and update take
# ("a", "s") from it.
d = {"a": 1}
d.update([("x", 1)] + [("a", "s")])
v = d["a"]
ps = [("a", "s")] + []
e = dict(ps)
w = e.get("a", 0)
t = (("a", "s"),) + ()
f = dict(t)
x = f.get("a", 0)
qs = [("a", "s")] * 2
it = iter(qs)
next(it)
g = dict(it)
y = g.get("a", 0)
