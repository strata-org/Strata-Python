# PyLate v0 finds a for loop over an object with __getitem__ but no __iter__.
class Seq:
    def __getitem__(self, i: int) -> int:
        if i > 2:
            raise IndexError(i)
        return i


def walk(s: Seq) -> int:
    t = 0
    for x in s:
        t = t + x
    return t


r = walk(Seq())
