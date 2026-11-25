# The comprehension's names are its own: the function's k and v are unchanged after it.
def f():
    k = "K"
    v = "V"
    d = {k: v for k, v in [("a", 1)] for _ in [0]}
    print(d, k, v)

f()
