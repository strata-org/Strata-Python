"""`use-before-def`: a method's annotation names a later class.

CPython evaluates it when the class body runs, and raises NameError.
"""
class A:
    def m(self, other: B) -> int:
        return 1


class B:
    pass


a = 1
