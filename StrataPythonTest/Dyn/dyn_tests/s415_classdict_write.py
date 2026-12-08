# Test: a write into the class's own dict through __classdict__, whose effect in CPython 3.12
# depends on its type cache; the model stops with a gap before the write
class C:
    x = 1
    def peek(self):
        return __classdict__
h = C().peek()
print("before", h["x"])
h["x"] = 2
print("after", C.x)
