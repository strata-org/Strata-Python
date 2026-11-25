# pkg.sub binds C under an if statement, so sub.C stands for no single binding, also when sub comes
# from "from pkg import sub" or "import pkg.sub as s".
from pkg import sub
import pkg.sub as s


def f(x: sub.C, y: s.C, z: "sub.C") -> int:
    w: sub.C = 0
    return w
