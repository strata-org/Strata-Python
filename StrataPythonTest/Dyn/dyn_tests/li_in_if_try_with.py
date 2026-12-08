from pyhard import loop_invariant, OLD

class Ctx:
    def __enter__(self):
        return self

    def __exit__(self, *a):
        return False

def f(n, flag):
    i = 0
    if flag:
        loop_invariant(lambda: i <= n)
        while i < n:
            i += 1
    else:
        loop_invariant(lambda: i <= n)
        while i < n:
            i += 1
    try:
        loop_invariant(lambda: i >= 0)
        while i > 0:
            i -= 1
        if flag:
            raise ValueError
    except ValueError:
        loop_invariant(lambda: i <= n)
        while i < n:
            i += 1
    else:
        loop_invariant(lambda: i <= n)
        while i < n:
            i += 1
    finally:
        loop_invariant(lambda: i == n)
        while i > n:
            i -= 1
    with Ctx():
        loop_invariant(lambda: i <= n)
        while i < n:
            i += 1
    for k in range(1):
        loop_invariant(lambda: i <= n)
        while i < n:
            i += 1
    else:
        loop_invariant(lambda: i == n)
        while i < n:
            i += 1
    j = 0
    while j < 1:
        j += 1
    else:
        loop_invariant(lambda: i == n)
        while i < n:
            i += 1
    return i

print(f(2, True), f(2, False))
