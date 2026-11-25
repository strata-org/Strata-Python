# A call of a name that an import binds to a json function is checked against the function that
# the name has in the call's own scope (unmodelled-member): g is json.dumps in f, where dumps
# takes no second argument, and json.loads at the module level, where loads takes s. The model
# rules reject the read of g in f too (model-names): they don't follow a model import in a function.
from json import loads as g


def f() -> str:
    from json import dumps as g
    return g(1, 2)


print(g(s="1"))
