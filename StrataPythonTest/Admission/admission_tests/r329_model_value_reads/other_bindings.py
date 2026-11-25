# Other bindings that may give a name the model value, each followed by a write of f into it, which
# is rejected (model-callbacks): a starred target, a conditional value, a for over a display, a
# display read through a subscript, and ys += [v]. The rule reads a name's bindings in any order,
# so ys += [lib.mk()] counts as a write into ys too, which that same statement may have given the
# model value.
import lib


def f() -> None:
    pass


def g(flag: bool) -> None:
    a, *rest = lib.mk(), 0
    a.a = f
    b = lib.mk() if flag else None
    b.a = f
    for k in [lib.mk()]:
        k.a = f
    xs = [lib.mk()]
    xs[0].a = f
    ys = []
    ys += [lib.mk()]
    ys[0].a = f
