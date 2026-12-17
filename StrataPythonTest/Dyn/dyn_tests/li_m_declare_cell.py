from pyhard import loop_invariant, OLD

def f(n):
    total: int = 0
    i = 0
    loop_invariant(lambda: total >= 0)
    while i < n:
        total: int = total + i
        i += 1
    return total

print(f(4))
