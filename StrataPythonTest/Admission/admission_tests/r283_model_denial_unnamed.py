# The model's class E binds K to sys.setrecursionlimit (r283_model_denial_unnamed.specs). An
# instance of E may reach the module without E being named, e.g. in except Exception as e, so
# the module is rejected while the models have such a class. CPython sets the recursion limit if
# h raises an E.
import lib

try:
    lib.h()
except Exception as e:
    e.K(10)
