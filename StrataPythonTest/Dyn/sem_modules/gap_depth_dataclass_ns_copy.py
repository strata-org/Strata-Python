# CPython 3.12, with 100 frames below this module, runs this path through the hash of a key of a
# dataclass namespace, which inspect.get_annotations copies, 147 levels deep and raises
# RecursionError at 148. The model stops with a gap where the class is made, at the key, which
# isn't exactly a str.
from dataclasses import dataclass
class S(str):
    def __hash__(self):
        self.k += 1
        if self.k == 2 and self.n > 0:
            make(self.n - 1)
        return str.__hash__(self)
def make(n):
    s = S("x")
    s.k = 0
    s.n = n
    C = type("C", (), {"__module__": __name__, s: 1})
    dataclass(C)
try:
    make(148)
    print('ok')
except RecursionError:
    print('RecursionError')
