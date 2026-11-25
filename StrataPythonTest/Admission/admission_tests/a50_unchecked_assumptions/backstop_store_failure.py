# In the call g({}, [1]), the store d[k] = 1 records its dispatch row and then fails to hash k, so
# it never finishes normally there: the run has no state after it in that context, and no rule
# is checked but model-special-methods, which no model value reaches here.
def g(d, k):
    try:
        d[k] = 1
    except TypeError:
        pass


g({}, "a")
g({}, [1])
