# A class statement in a loop binds a new class to K on each pass: isinstance(objs[0], K) is
# False.
objs = []
for i in range(2):
    class K:
        pass
    objs.append(K())

while len(objs) < 3:
    class W:
        pass
    objs.append(W())
