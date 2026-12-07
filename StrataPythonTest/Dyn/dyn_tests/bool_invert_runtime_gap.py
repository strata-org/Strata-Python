# Test: a ~ on a bool at run time stops with a gap, since CPython then writes __warningregistry__ into the module; ~(not 0), which CPython folds and the translator doesn't, still lowers to py.invert
b = True
v = ~b
a = ~(not 0)
