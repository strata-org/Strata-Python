# list() over an object with only __getitem__ iterates through it: getitem-iteration.
class Seq:
    def __getitem__(self, i: int) -> int:
        if i > 2:
            raise IndexError(i)
        return i


def walk(s: Seq) -> list:
    first = s[0]
    return list(s)


r = walk(Seq())
