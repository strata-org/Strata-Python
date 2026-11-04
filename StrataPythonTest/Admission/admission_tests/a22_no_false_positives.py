# Code that the class rules must admit: a class of the program's own named like a collection,
# an attribute written on a parameter that shares a method's name, and an annotation followed
# by a value.
class Counter:
    def __len__(self) -> int:
        return 0


class Hits(Counter):
    def __len__(self) -> int:
        return 1


class Node:
    def head(self) -> int:
        return 0


def link(head) -> None:
    head.val = 1


class Field:
    x: int
    x = 0
