# A call of a method on a receiver whose type the syntax doesn't show is admitted, whatever its
# arguments: it may raise TypeError or AttributeError, or run a method of a program class or any
# admitted method that its arguments bind.
class Stack:
    def pop(self, k: int) -> int:
        return k


def take(d, k: int) -> int:
    return d.pop(k)


def wrong(d) -> int:
    return d.pop(1, 2, 3)


print(take({3: 4}, 3), take(Stack(), 3))
try:
    wrong(5)
except TypeError:
    print("TypeError")
except AttributeError:
    print("AttributeError")
