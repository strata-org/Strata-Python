# A length hint that super() calls, and that changes the dict that a loop iterates.
class Src:
    def __init__(self, d: dict[str, int]) -> None:
        self.d = d

    def __iter__(self) -> "Src":
        return self

    def __next__(self) -> str:
        raise StopIteration

    def __length_hint__(self) -> int:
        self.d[str(len(self.d))] = 1
        return 0


class Sub(Src):
    def hint(self) -> int:
        return super().__length_hint__()


def main(d: dict[str, int]) -> int:
    s = Sub(d)
    n = s.hint()
    for k in d:
        xs = list(s)
        n = n + 1
    return n


print(main({"a": 1}))
