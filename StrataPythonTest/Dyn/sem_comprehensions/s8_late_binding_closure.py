# Lambdas in the value capture a tuple-target name; all see its last value.
def f():
    d = {k: (lambda: v) for k, v in [("a", 1), ("b", 2)]}
    print(d["a"](), d["b"]())

f()
