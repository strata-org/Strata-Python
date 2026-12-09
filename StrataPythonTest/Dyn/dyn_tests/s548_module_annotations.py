# Module-level annotations: the first one makes __annotations__, and later ones add to it.
x: int = 1
y: str
print(__annotations__)
__annotations__["z"] = float
w: bool = True
print(sorted(__annotations__), x, w)
