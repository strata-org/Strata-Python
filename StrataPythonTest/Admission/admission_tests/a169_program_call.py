# A plain program class may define __call__: its instances pass no parameter of a model callable
# that takes any argument.
class Counter:
    def __init__(self) -> None:
        self.n = 0

    def __call__(self, k: int) -> int:
        self.n = self.n + k
        return self.n


def main() -> int:
    c = Counter()
    return c(1)
