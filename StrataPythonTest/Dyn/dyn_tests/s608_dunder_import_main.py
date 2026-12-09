# __import__("__main__") stops with a gap.
def helper(x): return x + 1
m = __import__("__main__")
print(hasattr(m, "helper"))
