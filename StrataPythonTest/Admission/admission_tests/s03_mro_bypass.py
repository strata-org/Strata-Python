# Overrides that bypass the class hierarchy, or a builtin collection's own lookup, through any
# spelling of the base.
from typing import Dict


class Meta:
    def __instancecheck__(cls, o):
        return True


class Fake:
    __class__ = int


class D1(dict):
    def __missing__(self, k):
        return 0


class D2(Dict[str, int]):
    def __getitem__(self, k):
        return 1


class D3(D1):
    def __len__(self):
        return 0


class Mixin:
    def __contains__(self, x):
        return True


class D4(Mixin, list):
    pass


Base = dict


class D5(Base):
    def __getitem__(self, k):
        return 2


class Late(Forward):
    def __len__(self):
        return 3


class Forward(set):
    pass


from typing import Dict as Mapping
A1 = dict
A2 = A1


class D6(Mapping):
    def __getitem__(self, k):
        return 4


class D7(A2):
    def __len__(self):
        return 5
