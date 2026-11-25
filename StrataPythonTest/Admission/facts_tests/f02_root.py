# PyLate v0 also analyses a fully annotated function from its annotations alone. Its parameter is a
# bool, and no class can subclass bool, so the analysis assumes nothing about what outside code
# passes it.
def double(x: bool) -> int:
    return x * 2


y = double(True)
