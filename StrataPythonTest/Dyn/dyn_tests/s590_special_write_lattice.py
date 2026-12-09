# A write of __eq__ to the top class of a lattice of 17 levels of two classes, each over both
# classes of the level above, in a program without a write to __bases__.
class R: pass
a, b = R, R
for i in range(17):
    a, b = type("A%d" % i, (a, b) if a is not b else (a,), {"__module__": "__main__"}), type("B%d" % i, (a, b) if a is not b else (a,), {"__module__": "__main__"})
R.__eq__ = lambda self, o: True
print(a() == 1)
