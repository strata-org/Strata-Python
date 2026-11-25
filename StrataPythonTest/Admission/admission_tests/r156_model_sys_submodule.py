# Every member of a module below sys is rejected, also through a model that declares the module,
# here sys._monitoring, and through a model alias into it.
import lib

seen = [0]


def cb(code, offset) -> None:
    seen[0] = seen[0] + 1


def g() -> int:
    return 1


lib.use(2, "probe")
lib.reg(2, 1, cb)
lib.se(2, 1)
x = g()
print(seen[0])
