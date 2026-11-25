# Iterators in the types that stubs return are open, and zip[int] is no type in CPython 3.12.
class Holder:
    items: map


def pairs() -> zip: ...


def numbered() -> enumerate[int]: ...


def held() -> Holder: ...


def bad(x: zip[int]) -> int:
    return 1
