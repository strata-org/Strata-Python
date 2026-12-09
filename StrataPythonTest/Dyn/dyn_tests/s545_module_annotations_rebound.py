# The annotation store is STORE_SUBSCR on the value of __annotations__, not a global store:
# it dispatches to the __setitem__ of the dict that __annotations__ holds.
class D(dict):
    def __setitem__(self, k, v):
        print("D.__setitem__", k)
        super().__setitem__(k, v)

x: int = 1
__annotations__ = D()
y: str = "a"
print(sorted(__annotations__), x, y)
