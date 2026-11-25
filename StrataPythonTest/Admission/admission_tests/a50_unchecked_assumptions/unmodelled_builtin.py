# sorted is a builtin that PyLate v0 doesn't model, so it doesn't analyse this module, and no rule
# is checked but model-special-methods, which no model value reaches here.
xs = sorted([3, 1, 2])
