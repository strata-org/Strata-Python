# The model's class E, a subclass of B, binds K to sys.setrecursionlimit
# (r284_model_denial_base.specs). An instance of E may reach the module as a B, in
# except lib.B as b, so the module is rejected while the models have such a class.
import lib

try:
    lib.h()
except lib.B as b:
    b.K(10)
