# After next gives an element, a builtin iterator over a tuple may still give more: dict(it)
# takes ("a", "s"), and so does an update from the loop's own iterator inside the loop, or after a
# break. A next through a value that may be either iterator, or a loop over one of two iterators
# made at one site, may leave the other one untouched.
it = iter((("x", 1), ("a", "s")))
next(it)
d = dict(it)
v = d.get("a", 0)
ps = (("x", 1), ("a", "s"))
jt = iter(ps)
e = {"a": 1}
for p in jt:
    e.update(jt)
w = e["a"]
qs = (("a", "s"),)
it1 = iter(qs)
it2 = iter(qs)
n = len(qs)
kt = it1 if n > 5 else it2
next(kt, None)
f = {"a": 1}
f.update(it1)
x = f["a"]
its = []
for i in [0, 1]:
    its.append(iter(qs))
for q in its[0]:
    pass
g = {"a": 1}
g.update(its[1])
y = g["a"]
ts = (("a", 1), ("b", 2))
lt = iter(ts)
for r in lt:
    break
h = {}
h.update(lt)
z = h.get("b", "x")
mt = iter(ts)
k = {}
for r in mt:
    k = dict(mt)
u = k.get("b", "x")
