"""`property-accessor`: a setter with no property before it.

CPython raises NameError when the class body runs.
"""
class A:
    @x.setter
    def x(self, v: int) -> None:
        pass


a = A()
