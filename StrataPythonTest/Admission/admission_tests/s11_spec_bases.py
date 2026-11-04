# A class from a spec module has bases the pass doesn't know, so it can't be a base yet: it
# might be a builtin collection or a metaclass.
from mylib import Base
import mylib


class D(Base):
    def __getitem__(self, k):
        return 0


class M(mylib.Meta):
    pass
