# As attribute_binding.py, with an instance of a program class with __radd__ written through n
# (model-callbacks).
import lib

hits = []


class K:
    def __radd__(self, other: int) -> int:
        hits.append(1)
        return 0


def g() -> None:
    c = lib.mk()
    n = c.nxt
    n.a = K()
    d = lib.mk()
    d.a = n.a
    lib.register(d)
    assert hits == []
