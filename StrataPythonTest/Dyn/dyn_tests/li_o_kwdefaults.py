from pyhard import loop_invariant, OLD

# OLD(k) is what the call bound to k, even after the body writes into f.__kwdefaults__: the first
# call binds k = 1, the second k = 5.
def f(*, k=1):
    f.__kwdefaults__["k"] = 5
    i = 0
    loop_invariant(lambda: OLD(k) == 1)
    loop_invariant(lambda: OLD(k) == k)
    while i < 2:
        i += 1
    return (i, k)

print(f())
print(f())
