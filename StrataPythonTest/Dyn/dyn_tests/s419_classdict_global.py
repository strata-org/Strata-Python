# Test: a run that ends with the class's own dict, read through __classdict__, in a global: the trace
# doesn't render it
class C:
    x = 1
    def peek(self):
        return __classdict__
h = C().peek()
print("before", h["x"])
