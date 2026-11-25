# A PySpec model module is rejected as a value (r249_model_module_values.specs): y[0].sr(10) would
# set the recursion limit through the model's import of sys.setrecursionlimit into lib.sub, where
# no rule sees it. The name rules reject [lib.sub] and k = lib.sub, and the rules for PySpec
# models reject [k], since k stands for lib.sub too.
import lib.sub

y = [lib.sub]
y[0].sr(10)
k = lib.sub
z = [k]
print(y[0].f(), z)
