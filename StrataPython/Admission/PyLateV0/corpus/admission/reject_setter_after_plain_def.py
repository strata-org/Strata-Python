"""`property-accessor`: a setter that follows a plain method, not a property.

CPython raises AttributeError when the class body runs.
"""
class A:
    def x(self) -> int:
        return 0

    @x.setter
    def x(self, v: int) -> None:
        pass


a = A()
