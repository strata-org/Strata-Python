# list(s) first asks s for its length: CPython calls __len__, which raises ZeroDivisionError before
# r is set, so the handler reads r = 0.
class It:
    def __init__(self, d: int) -> None:
        self.d = d

    def __iter__(self) -> "It":
        return self

    def __next__(self) -> int:
        raise StopIteration

    def __len__(self) -> int:
        return 10 // self.d


def main(d) -> int:
    s = It(d)
    r = 0
    try:
        xs = list(s)
        r = "listed"
        len(s)
    except ZeroDivisionError:
        print(r * 2)
        return 0
    return len(xs)


main(0)
