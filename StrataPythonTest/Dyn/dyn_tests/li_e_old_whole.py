# Test: loop invariants that are each one OLD(...) call, of a name, a comparison and a call, the
# last in parentheses: each instruction keeps the range of the whole invariant, so that the
# invariant's text read again at that range holds its OLD.
from pyhard import loop_invariant, OLD

def f(n, xs):
    i = 0
    loop_invariant(lambda: OLD(n))
    loop_invariant(lambda: OLD(n > 0))
    loop_invariant(lambda: (OLD(len(xs))))
    while i < 2:
        i += 1
    return i

print(f(4, [1]))
