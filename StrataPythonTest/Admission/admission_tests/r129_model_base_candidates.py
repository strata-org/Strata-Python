# A base that may be a PySpec model class, alone or as one of two candidates.
from lib import Base


class A:
    pass


flag = len("ab") == 2


class C(Base if flag else A):
    pass


class D(Base):
    pass
