# `in` on an object with only __getitem__ iterates through it: getitem-iteration.
class Seq:
    def __getitem__(self, i: int) -> int:
        if i > 2:
            raise IndexError(i)
        return i


def walk(s: Seq) -> bool:
    return 2 in s


r = walk(Seq())
