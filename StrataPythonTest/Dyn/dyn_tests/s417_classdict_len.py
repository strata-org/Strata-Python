# Test: len() of the class's own dict, read through __classdict__: the model's namespace doesn't hold
# every entry of CPython's, so it stops with a gap
class C:
    x = 1
    def peek(self):
        return __classdict__
h = C().peek()
print("before", h["x"])
print(len(h))
