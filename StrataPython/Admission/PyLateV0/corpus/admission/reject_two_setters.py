"""`duplicate-method`: a property setter defined twice.

CPython keeps the second, so `a.x = 1` raises ValueError. The analysis keeps the first.
"""
class A:
    def __init__(self) -> None:
        self._x = 0

    @property
    def x(self) -> int:
        return self._x

    @x.setter
    def x(self, v: int) -> None:
        self._x = v

    @x.setter
    def x(self, v: int) -> None:
        raise ValueError("second setter")


a = A()
a.x = 1
