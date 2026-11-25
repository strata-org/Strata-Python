# The two calls of g share one line but are two contexts. In g(1), x() can only raise, so the
# run has no state after it there, and no rule is checked but model-special-methods, which no
# model value reaches here.
def h():
    return 1


def g(x):
    try:
        x()
    except TypeError:
        pass


g(h); g(1)
