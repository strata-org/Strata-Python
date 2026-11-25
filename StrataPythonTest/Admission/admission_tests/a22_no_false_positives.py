# Code that the class rules must admit: a class of the program's own named like a collection,
# and an attribute written on a parameter that shares a method's name.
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

