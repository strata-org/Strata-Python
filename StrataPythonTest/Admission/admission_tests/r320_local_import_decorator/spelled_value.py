# The decorator value is the module's own function, not dataclasses.dataclass, although the
# function unused imports dataclass as value: @value(frozen=True) makes C the int 5, so the
# class-decorator rule rejects it, as in other_spelling.py, where only the local alias differs.
def value(**kw):
    return lambda c: 5


@value(frozen=True)
class C:
    x: int


def unused() -> None:
    from dataclasses import dataclass as value
