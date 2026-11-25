# The left operand of `in` or `not in` goes to the right operand's __contains__, which a program
# class may define to keep it (r295_model_contains_operand.specs): xs is then written after the
# call, so it isn't a pure read there. The forms are xs in b, xs not in b, xs in b in a lambda, and
# "a" in xs in b, where xs is also the left operand of the chain's second in.
import lib


def progress(n: int) -> None:
    print("program code ran", n)


class Box:
    def __init__(self) -> None:
        self.kept: list[str] = []

    def __contains__(self, v: list[str]) -> bool:
        self.kept = v
        return True


def in_test() -> int:
    b = Box()
    xs = ["a"]
    r = lib.send(xs)
    if xs in b:
        b.kept.append(progress)
    return r + lib.flush()


def not_in_test() -> int:
    b = Box()
    xs = ["a"]
    r = lib.send(xs)
    ok = xs not in b
    b.kept.append(progress)
    return r + lib.flush()


def in_lambda() -> int:
    b = Box()
    xs = ["a"]
    r = lib.send(xs)
    check = lambda: xs in b
    if check():
        b.kept.append(progress)
    return r + lib.flush()


def chained() -> int:
    b = Box()
    xs = ["a"]
    r = lib.send(xs)
    if "a" in xs in b:
        b.kept.append(progress)
    return r + lib.flush()


def constant_right() -> int:
    xs = ["a"]
    r = lib.send(xs)
    if xs in [["a"], ["b"]]:
        return r
    return r + lib.flush()
