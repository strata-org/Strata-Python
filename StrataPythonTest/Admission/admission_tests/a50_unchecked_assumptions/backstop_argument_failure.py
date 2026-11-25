# In the call g(1), "ab".find(x) records its dispatch row and then fails on its argument, so it
# never returns there: the run has no state after it in that context, and no rule is checked but
# model-special-methods, which no model value reaches here.
def g(x):
    try:
        n = "ab".find(x)
    except TypeError:
        pass


g("a")
g(1)
