# As attribute_binding.py, with an instance of a program class with __format__ written through n
# (model-callbacks).
import lib

hits = []


class K:
    def __format__(self, spec: str) -> str:
        hits.append(1)
        return "k"


def g() -> None:
    c = lib.mk()
    n = c.nxt
    n.a = K()
    d = lib.mk()
    d.a = n.a
    lib.register(d)
    assert hits == []
