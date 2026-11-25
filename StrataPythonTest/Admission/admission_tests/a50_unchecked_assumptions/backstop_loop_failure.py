# In the call g(0), the loop can't get an iterator from 0, so it never finishes normally there:
# the run has no state after it in that context, and no rule is checked but model-special-methods,
# which no model value reaches here.
def g(v):
    try:
        for x in v:
            pass
    except TypeError:
        pass


g([1])
g(0)
