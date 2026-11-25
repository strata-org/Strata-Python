# f's annotation dc: int makes dc a local of f, so its read of dc isn't the module's dataclass,
# which the name rules would reject as dataclass used as a value; it raises UnboundLocalError,
# which the handler catches.
from dataclasses import dataclass as dc


def f() -> None:
    dc: int
    try:
        print(dc)
    except NameError:
        pass


f()
