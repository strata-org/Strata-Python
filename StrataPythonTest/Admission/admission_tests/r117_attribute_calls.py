# getattr, hasattr, setattr and delattr where attribute syntax couldn't do the same, or used as
# values, and calls through getattr that are rejected as the calls that they stand for.
import dataclasses


class C:
    def __init__(self) -> None:
        self.x = 1

    def put(self, v: int) -> None:
        setattr(self, "__p", v)


def f() -> int:
    return 1


c = C()
delattr(c, "x")
n = "x"
delattr(c, n)
setattr(c, "a-b", 1)
print(getattr(c, "class"))
g = getattr
print(sorted([c], key=getattr))
names = "__globals__"
print(getattr(f, names))
print(getattr(c, "__class__"))
print(getattr("{0.__globals__}", "format")(f))
setattr(C, "x", 1)
print(getattr(str, "format")("{0.__globals__}", f))
D = getattr(dataclasses, "dataclass")(C)
fld = getattr(dataclasses, "field")(hash=True, compare=False)
