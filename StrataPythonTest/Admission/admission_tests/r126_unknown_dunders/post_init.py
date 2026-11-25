# A post-init hook that super() calls, and that changes the dict that a loop iterates.
from dataclasses import dataclass


class Base:
    def __post_init__(self) -> None:
        self.d[str(len(self.d))] = 1


@dataclass(frozen=True)
class P(Base):
    d: dict[str, int]

    def touch(self) -> None:
        super().__post_init__()


def main(d: dict[str, int]) -> int:
    P(d).touch()
    n = 0
    for k in d:
        p = P(d)
        n = n + 1
    return n


print(main({"a": 1}))
