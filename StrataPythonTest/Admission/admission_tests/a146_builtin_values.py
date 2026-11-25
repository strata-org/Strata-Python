# A builtin whose admitted form is CPython's whole signature may be used as a value, e.g. sorted and
# len: a call through another name can't take a form that the list doesn't admit.
s = sorted
f = len
print(s([3, 1], key=None), f([1]))
