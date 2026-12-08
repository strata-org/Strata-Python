# The __class__ cell is filled inside type.__new__, before __init_subclass__ runs, so hook(),
# which __init_subclass__ calls while A is created, returns (A, A), as in CPython.
class Base:
    def __init_subclass__(cls):
        print(cls.hook() == (cls, cls))

    @classmethod
    def hook(cls):
        return cls


class A(Base):
    @classmethod
    def hook(cls):
        return super().hook(), __class__
