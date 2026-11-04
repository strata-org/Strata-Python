# A dataclass's field binds an instance attribute too: the generated __init__ writes self.keys, so
# a field named keys is rejected like every other binding of keys (keys-binding), since CPython
# calls it for f(**o), dict(o) and d.update(o).
from dataclasses import dataclass


class K:
    def __call__(self):
        return ["a"]


@dataclass(frozen=True)
class D:
    keys: K

    def __getitem__(self, k):
        return 1


def f(**kw):
    return kw


print(f(**D(K())))
