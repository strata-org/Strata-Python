# list(s) first asks s for its length: CPython calls __len__, which adds a key to d while the loop
# iterates d, so the loop raises RuntimeError, and mutation-during-iteration must not be checked.
class Src:
    def __init__(self, d: dict[str, int]) -> None:
        self.d = d

    def __iter__(self) -> "Src":
        return self

    def __next__(self) -> int:
        raise StopIteration

    def __len__(self) -> int:
        self.d[str(len(self.d))] = 1
        return 0


def main(d) -> int:
    s = Src(d)
    n = len(s)
    for k in d:
        xs = list(s)
        n = n + 1
    return n


print(main({"a": 1}))
