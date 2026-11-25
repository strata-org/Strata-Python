# No match statement (PATMAT-1), and no PEP 695 type parameters or type statement (ANNO-2).
x = 1
match x:
    case 1:
        y = 0
    case _:
        y = 1


def first[T](xs: list[T]) -> T:
    return xs[0]


class Box[T]:
    pass


type Pair = tuple[int, int]


class Point:
    pass


match x:
    case Point():
        y = 2
