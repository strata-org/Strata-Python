# A builtin iterator reads its list when next runs, not when iter makes it: it gives the str that
# an append adds after iter, also to an empty list or in a loop, and nothing after clear or pop.
# An in test takes elements from it.
xs = [1]
it = iter(xs)
xs.append("s")
a = next(it)
b = next(it)
ys = [1]
jt = iter(ys)
ys.clear()
c = next(jt, "d")
zs = [1]
kt = iter(zs)
zs.pop()
e = next(kt, "d")
es = []
lt = iter(es)
es.append("s")
f = next(lt, 0)
ws = [1]
mt = iter(ws)
ws.append("s")
for x in mt:
    g = x * 2
vs = [1]
nt = iter(vs)
h = 1 in nt
i = next(nt, "d")
