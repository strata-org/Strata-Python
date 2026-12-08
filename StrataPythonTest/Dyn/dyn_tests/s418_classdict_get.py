# Test: dict.get on the class's own dict, read through __classdict__: the model stops with a gap
class C:
    x = 1
    def peek(self):
        return __classdict__
h = C().peek()
print("before", h["x"])
print(h.get("x"))
