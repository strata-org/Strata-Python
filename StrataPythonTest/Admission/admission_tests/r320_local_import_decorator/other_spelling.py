# As spelled_value.py, with the unused function's alias spelled other.
def value(**kw):
    return lambda c: 5


@value(frozen=True)
class C:
    x: int


def unused() -> None:
    from dataclasses import dataclass as other
