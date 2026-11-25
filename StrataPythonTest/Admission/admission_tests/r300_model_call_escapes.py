# A container passed by name escapes through another argument of the same call
# (r300_model_call_escapes.specs): the call passes it only at its argument positions, the name as
# an argument, a keyword argument's value, or an element of a display argument, through displays
# only, and not inside *x. Any other occurrence inside the call counts as one outside it, so each
# of these is rejected, whether the dict is bound to a display or to a dict comprehension.
import lib

kept = []


def keep(x: dict[str, bool]) -> int:
    kept.append(x)
    return 1


def stash(xs: list[dict[str, bool]]) -> int:
    kept.append(xs[0])
    return 1


def appended() -> None:
    ys = []
    x = {"a": True}
    lib.take(x, ys.append(x) or 1)
    ys[0]["a"] = appended


def appended_comprehension() -> None:
    ys = []
    x = {k: True for k in ["a"]}
    lib.take(x, ys.append(x) or 1)
    ys[0]["a"] = appended


class W:
    def __bool__(self) -> bool:
        print("program code runs inside the library")
        return True


def bool_hook() -> None:
    ys = []
    x = {"a": True}
    lib.take(x, ys.append(x) or 1)
    ys[0]["a"] = W()


def bool_hook_comprehension() -> None:
    ys = []
    x = {k: True for k in ["a"]}
    lib.take(x, ys.append(x) or 1)
    ys[0]["a"] = W()


def through_helper() -> None:
    x = {"a": True}
    lib.take(x, keep(x))
    kept[0]["a"] = through_helper


def through_helper_comprehension() -> None:
    x = {k: True for k in ["a"]}
    lib.take(x, keep(x))
    kept[0]["a"] = through_helper


def in_display() -> None:
    d = {k: True for k in ["a"]}
    lib.take2(d, [keep(d)])


def as_keyword() -> None:
    d = {k: True for k in ["a"]}
    lib.take(d, n=keep(d))


def display_in_call() -> None:
    d = {k: True for k in ["a"]}
    lib.take2(d, [stash([d])])


def starred() -> None:
    d = {k: True for k in ["a"]}
    lib.take(d, *[keep(d)])
