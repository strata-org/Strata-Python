# super.__init__ without arguments reads the calling frame in CPython: the model stops with a gap.
e = super.__new__(super)
try:
    super.__init__(e)
except RuntimeError as x:
    print("RuntimeError", x)
