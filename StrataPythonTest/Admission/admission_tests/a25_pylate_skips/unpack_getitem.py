# Unpacking an object runs its __getitem__, which PyLate v0 doesn't follow.
class Seq:
    def __getitem__(self, i: int) -> int:
        if i > 2:
            raise IndexError(i)
        return i


def walk(s: Seq) -> int:
    first = s[0]
    a, b, c = s
    return a


r = walk(Seq())
