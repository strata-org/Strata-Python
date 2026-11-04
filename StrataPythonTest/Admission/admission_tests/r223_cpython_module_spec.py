# The pass reads no spec of a CPython module other than sys and json: the spec of timeit
# (r223_cpython_module_spec.specs) leaves timeit unmodelled, so the import and timeit.timeit,
# which runs the code in a string, are rejected.
import timeit

print(timeit.timeit("print('dynamic code ran')", number=1) >= 0.0)
