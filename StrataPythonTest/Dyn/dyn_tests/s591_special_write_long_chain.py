# A write of __eq__ to the top class of a chain of 1,001 subclasses, in a program without a
# write to __bases__.
class R: pass
c = R
for i in range(1001):
    c = type("C%d" % i, (c,), {"__module__": "__main__"})
R.__eq__ = lambda self, o: True
print(c.__eq__ is R.__eq__, len(c.__mro__))
