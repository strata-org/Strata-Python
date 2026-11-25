# The second clause changes the dict that the first clause iterates.
def f():
    src = {"a": 1, "b": 2}
    try:
        d = {k: v for k in src for v in [src.pop(k)]}
        print("ok", d)
    except RuntimeError as e:
        print("RuntimeError", e)

f()
