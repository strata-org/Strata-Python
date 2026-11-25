# A builtin whose admitted forms are only some of CPython's is rejected other than as a callee
# (unmodelled-builtin): a call through another name may take a form that the list doesn't admit,
# e.g. min with default= or iter with a sentinel. type and super are rejected so by their own rules
# (dynamic-code, unmodelled-builtin). A dunder of a builtin function is rejected too, e.g.
# iter.__call__, which calls it the same way (unmodelled-dunder).
def f():
    return 1


m = min
print(m([], default=0))
i = iter
print(list(i(f, 1)))
print(list(iter.__call__(f, 1)))
print(type, super, max)
